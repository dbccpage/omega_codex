import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.KuriharaFormsDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.RepresentationSystems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.WideTori.AuxiliaryPrimes
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {S : Lev D.K} (θ : Sys D Λ) {x : 𝔸 D.B Λ S →+* R} {Q : ι → Marked p} {d d' : Finset ι → R}

variable (x Q) in
structure Sys.Through : Prop extends IsNew D.K S.S Q where
  level : D.IsGoodModulus S.S
  good : ∀ i, D.Good (Q i).w
  root : ∀ i, (θ.H (Q i).w).eval 1 = 0
  branch : ∀ i, D.branch Λ θ.b (inK D.K (Q i).φ) = 1
  through : ∀ i, chi x (inK D.K (Q i).φ) = 1

theorem exists_tame [IsLocalRing R] (x : 𝔸 D.B Λ S →+* R) {T : Lev D.K} (hT : D.IsGoodModulus T.S) (h : S.S ⊆ T.S)
    (hQ : IsNew D.K (pPlaces p) Q) (hm : ∀ i, (Q i).w ∈ T.S) {Z} (hZ : IsPrimeSet D.K.toSubgroup Z) :
    ∃ T' : Lev D.K, T.S ⊆ T'.S ∧ D.IsGoodModulus T'.S ∧ D.CStable (T'.S \ T.S) ∧
      AreTame T' (Sum.elim (fun i => (Q i).τ) fun i => (Q i).φ) ∧
      ∀ w ∈ T'.S \ T.S, w ∉ Z ∧ ∀ φ : D.GK, w.IsFrob D.K φ → D.B.ell φ ≠ 0 ∧
        ∀ P : Λ[X], P.coeff 0 = 1 → IsUnit (x (at' D.B S φ P)) := WideToriPoints.exists_tame x hT h hQ hm hZ

theorem AreTame.free (h : AreTame S (Sum.elim (fun i => (Q i).τ) fun i => (Q i).φ))
    (hx : ∀ i, chi x (inK D.K (Q i).τ) = 1 ∧ chi x (inK D.K (Q i).φ) = 1) {c : Finset ι → 𝔸 D.B Λ S}
    (hc : Expansion.form c (fun i => univ D.B Λ S (inK D.K (Q i).τ) - 1) (fun i => 1 - univ D.B Λ S (inK D.K (Q i).φ)) = 0)
    (J) : x (c J) = 0 := by
  have free : IsFreeFamily p fun k : ι ⊕ ι => Torus.ofCl _ S.S (cl D.K.toSubgroup S.S (k.elim (Q · |>.τ) (Q · |>.φ))) := fun k =>
    have : T1Space (Multiplicative ℤ_[p]) := inferInstanceAs (T1Space ℤ_[p])
    let ⟨a, e⟩ := h k; ⟨Torus.lift a, e.2⟩
  suffices ∀ a b, Expansion.form (fun J => x (c J)) a b = 0 from (Expansion.form_indicator (fun J => x (c J)) J).symm.trans (this _ _)
  intro a b
  obtain ⟨F, F1, F3⟩ : ∃ F : 𝔸 D.B Λ S →+* PowerSeries R, (∀ r, PowerSeries.constantCoeff (F r) = x r) ∧
      ∀ j : ι ⊕ ι, F (univ D.B Λ S (inK D.K (j.elim (Q · |>.τ) (Q · |>.φ)))) =
        PowerSeries.C (x (univ D.B Λ S (inK D.K (j.elim (Q · |>.τ) (Q · |>.φ))))) * (1 + PowerSeries.X * PowerSeries.C (j.elim a (-b))) := by
    simp only [univ_inK_eq_u]
    exact (Lead.exists_deformation free x (fun j => (PowerSeries.X * PowerSeries.C (j.elim a (-b)) : PowerSeries R))
      fun j => (by simp : PowerSeries.constantCoeff (PowerSeries.X * PowerSeries.C (j.elim a (-b))) = 0)).imp fun _ e => ⟨e.1, e.2.2⟩
  have o {g} (e : chi x g = 1) : x (univ D.B Λ S g) = 1 := congrArg Units.val e
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, o (hx _).1, o (hx _).2] at F3
  simpa using ((Expansion.HasExpansion.of_eq x hc.symm).lead F F1 (x := a) (y := b) (fun i => ⟨PowerSeries.C (a i), by simp [F3.1], by simp⟩)
    fun i => ⟨PowerSeries.C (b i), by simp [F3.2], by simp⟩).coeff.symm

variable {θ}
namespace Sys
theorem IsKurihara₂.map (h : θ.IsKurihara₂ x Q d) {R' : Type} [CommRing R'] (f : R →+* R') : θ.IsKurihara₂ (f.comp x) Q (f ∘ d) := fun T le g m =>
  let ⟨s, c, u, e, k⟩ := h T le g m
  ⟨s, c, u.map f, e, fun J => (congrArg f (k J)).trans (by rw [f.map_mul, f.map_mul]; rfl)⟩

theorem IsKurihara₂.raise (h : θ.IsKurihara₂ x Q d) {T : Lev D.K} (le : S.S ⊆ T.S) (hQ : ∀ i, (Q i).w ∉ T.S) :
    θ.IsKurihara₂ (x.comp (lower D.B le)) Q (x (θ.eul S (T.S \ S.S)) • d) := fun U k g m => by
  have e := Lead.Sys.eul_raise (𝒢 := Lead.tori D.K) (B := D.B) θ.toLead.H le hQ (Lead.plus_le k m)
  rw [θ.toLead_eul (Lead.ps _ _), θ.toLead_eul (Lead.ps _ _), θ.toLead_eul (Lead.ps _ _)] at e
  have e : θ.eul S (U.S \ (S.S ∪ primes D.K Q)) = lower D.B le (θ.eul T (U.S \ (T.S ∪ primes D.K Q))) * θ.eul S (T.S \ S.S) := e
  have := h U (le.trans k) g m
  simp only [e, x.map_mul, mul_assoc] at this
  rwa [show (x.comp (lower D.B le)).comp (lower D.B k) = x.comp (lower D.B (le.trans k)) from
    RingHom.ext fun a => congrArg x (Fix.push_push ..)]

theorem isKur_empty [IsEmpty ι] (hS : D.IsGoodModulus S.S) : θ.IsKurihara₂ x Q fun _ => x (θ.Θ S) := fun T le g _ => by
  have e := (θ.toLead_norm hS).lower_eq le ((θ.toLead_Ω hS le).2 g)
  rw [θ.toLead_eul (Lead.ps _ _)] at e
  refine ⟨1, fun _ => θ.Θ T, isUnit_one.map _, by simp [Expansion.form, Expansion.mono, Finset.prod_of_isEmpty], fun _ => ?_⟩
  rw [map_one, one_mul, show primes D.K Q = ∅ from Set.iUnion_of_empty _, Set.union_empty]
  exact (congrArg x e).trans (x.map_mul _ _)

variable (t : θ.Through x Q)
include t

theorem Through.toLead_H (i) : θ.toLead.H (Q i).w = θ.H (Q i).w := by
  rw [θ.toLead_H (t.deep i).isFrob, ← inK_of_mem, t.branch]; simp

theorem Through.thru : θ.toLead.Thru (S := S) x Q :=
  ⟨θ.toLead_norm t.level, θ.toLead_isEul t.level, t.toIsNew, Set.union_subset (Set.union_subset ((θ.toLead_Ω t.level subset_rfl).2 t.level)
    (Set.iUnion_subset fun i _ ⟨_, hg, e⟩ _ => e ▸ ⟨(D.good_smul (D.K_le_F hg)).2 (t.good i), (t.deep i).deep.smul hg⟩)) fun _ => Lead.good_of_gen,
    fun i => by rw [t.toLead_H, t.root], fun i => by rw [← univ_inK_eq_u]; exact congrArg Units.val (t.through i)⟩

theorem Through.lead_eq (h : θ.IsKurihara₂ x Q d) : θ.toLead.lead (S := S) x Q = d := Expansion.form_injective fun _ _ => t.thru.form_eq fun U f _ a => by
  rw [Expansion.mul_form]; exact a.lead ((θ.isKur_iff_lead t.level).1 h U f.le (t.thru.free f t.thru.le))



theorem Through.exists_isKur : ∃ d, θ.IsKurihara₂ x Q d := ⟨_, (θ.isKur_iff_lead t.level).2 fun T k o => (t.thru.isLead T k o).hasExpansion⟩
theorem Through.unique (h : θ.IsKurihara₂ x Q d) (h' : θ.IsKurihara₂ x Q d') : d = d' := (t.lead_eq h).symm.trans (t.lead_eq h')

theorem Through.shrink {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ↪ ι) (h : θ.IsKurihara₂ x Q d) {d'} (h' : θ.IsKurihara₂ x (Q ∘ e) d')
    (J) : d (J.map e) = (∏ i ∈ (Finset.univ.map e)ᶜ, x (algebraMap Λ _ (-(θ.H (Q i).w).derivative.eval 1))) * d' J := by
  rw [← t.lead_eq h, ← Through.lead_eq ⟨(t.thru.comp e).new, t.level, fun _ => t.good _, fun _ => t.root _, fun _ => t.branch _, fun _ => t.through _⟩ h']
  simp only [← t.toLead_H]
  exact t.thru.lead_comp e J
end Sys

end ArtinSoluble.L.Rep
