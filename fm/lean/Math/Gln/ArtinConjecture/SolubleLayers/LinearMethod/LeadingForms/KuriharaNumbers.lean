import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.Main
noncomputable section
namespace ArtinSoluble.L.KuriharaNumbers.Sys
open Lines Expansion
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L' : LimitField p} [B.Over L.toSubgroup] [B.Over L'.toSubgroup]
  {Λ R R' ι κ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [CommRing R] [CommRing R']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
  (θ : Sys B L Λ) (x : BoundaryTwist B L Λ R) (Q : ι → Marked p) {T : KuriharaLevel L}

def lead : Finset ι → R := θ.toLead.lead (S := x.T.lev) x.f Q

structure Thru : Prop where
  odd : p ≠ 2
  complex : TotallyComplex L.toSubgroup
  norm : θ.NormRel x.T.S
  const : ∀ w ∉ x.T.S, (θ.H w).coeff 0 = 1
  new : IsNew L x.T.S Q
  root : ∀ i, (θ.H (Q i).w).eval 1 = 0
  one : ∀ i, x.ch (Q i).φ = 1

theorem eul_toLead (Z) : θ.eul x Z = x.f ((Lead.full L).eul B θ.H x.T.lev Z) := congrArg x.f (full_ι _ _).symm

theorem coef_toLead (a) : x.coef a = x.f (algebraMap _ _ a) := congrArg x.f (IsScalarTower.algebraMap_apply _ _ _ _).symm

namespace Thru
variable {θ x Q} (t : θ.Thru x Q)
include t

theorem toLead : θ.toLead.Thru (S := x.T.lev) x.f Q :=
  ⟨t.norm.toLead, ⟨t.odd, t.complex, t.norm.H_smul, fun w m => t.const w m.2⟩, t.new, Set.subset_univ _, t.root, t.one⟩

theorem map (j : R →+* R') : θ.Thru (x.map j) Q := { t with one := (t.toLead.map j).one }

theorem lead_map (j : R →+* R') (J) : θ.lead (x.map j) Q J = j (θ.lead x Q J) := congrFun (t.toLead.lead_map j) J

theorem lead_raise (le : x.T ≤ T) (n : ∀ i, (Q i).w ∉ T.S) (J) : θ.lead (x.raise le) Q J = θ.eul x (T.S \ x.T.S) * θ.lead x Q J := by
  rw [eul_toLead]; exact congrFun (t.toLead.lead_raise (T := T.lev) le (Set.subset_univ _) n) J

theorem lead_comp (e : κ ↪ ι) (J : Finset κ) : θ.lead x Q (J.map e) =
    x.coef (∏ i ∈ (Finset.univ.map e)ᶜ, -(θ.H (Q i).w).derivative.eval 1) * θ.lead x (Q ∘ e) J := by
  rw [map_prod]; simp only [coef_toLead]; exact t.toLead.lead_comp e J

theorem expands (le : x.T ≤ T) (m : ∀ i, (Q i).w ∈ T.S) : ∃ c, θ.meas T =
    form c (fun i => ((Fam.edge B L T.S).univ Λ (cl L T.S (Q i).τ)).1 - 1) (fun i => 1 - ((Fam.edge B L T.S).univ Λ (cl L T.S (Q i).φ)).1) ∧
      ∀ J, x.f (lower le (c J)) = θ.eul x (T.S \ (x.T.S ∪ primes L Q)) * θ.lead x Q J := by
  rw [eul_toLead]; exact t.toLead.isLead T.lev (Lead.plus_le le m) (Set.subset_univ _)

theorem lead_eq_prod_mul_kuriharaNumber (k : θ.Through x Q) (J) : θ.lead x Q J = (∏ i, θ.cof x (Q i)) * θ.kurihara₂ x Q J := by
  refine congrFun (form_injective (c := θ.lead x Q) (c' := fun J => (∏ i, θ.cof x (Q i)) * θ.kurihara₂ x Q J) fun a b => t.toLead.form_eq fun U f F h => ?_) J
  let G : BoundaryTwist B L Λ (PowerSeries R) := ⟨⟨U.S, U.level⟩, F⟩
  have le : x.T ≤ G.T := Lead.le_plus.trans f.le
  have c : ∀ r, (G.f r).constantCoeff = x.f (lower le r) := h.const
  have := k.val_arc (F := G) (a := a) (b := b) ⟨le, fun i => f.le (Lead.mem_plus i), c, fun r => (c _).trans (by simp [BoundaryTwist.iwasawaTwist]),
    fun r => (coef_toLead G r).trans ((h.alg r).trans (congrArg _ (coef_toLead x r).symm)),
    fun i => (congrArg _ (h.tau i)).trans (by simp [System.cl_tau (t.new.deep i) (t.new.not_mem i)]),
    fun i => (congrArg _ (h.phi i)).trans (by rw [← BoundaryTwist.ch, t.one]; simp)⟩
  rw [mul_assoc, mul_form, eul_toLead] at this
  exact this

theorem cof_eq (i) : θ.cof x (Q i) = -x.coef ((θ.H (Q i).w).derivative.eval 1) := by
  rw [cof, System.apply_cofactor, ← BoundaryTwist.ch, t.one]; simp [BoundaryTwist.coef]

theorem through (r : θ.base.KuriharaRichHypotheses x.T.S x.iwasawaTwist) (s : ∀ i, IsUnit (x.coef ((θ.H (Q i).w).derivative.eval 1))) : θ.Through x Q :=
  ⟨t.norm, r, t.new.deep, t.new.not_mem, t.new.inj, fun i => by rw [System.apply_euler, ← BoundaryTwist.ch, t.one]; simp [t.root],
    fun i => by rw [← cof, t.cof_eq]; exact (s i).neg⟩

theorem artin (le : L' ≤ L) {θ' : Sys B L' Λ} {Q' : κ → Marked p} (t' : θ'.Thru (x.res le) Q') (π : κ → ι)
    (hQ : ∀ k, ∃ g ∈ L.toSubgroup, Q' k = g • Q (π k)) {σ : Type} [Fintype σ] {θs : σ → Sys B L Λ} (ts : ∀ s, (θs s).Thru x Q)
    (hn : Fintype.card κ = Fintype.card ι * Fintype.card σ) {r : ℕ} (hp : (r : R) = 0) (f : Lead.Free (Lead.plus x.T.lev Q) T.lev B) (l : x.T ≤ T)
    {β} (h : (r : Rg B Λ T) ∣ KuriharaNumbers.norm T le (θ'.meas _) - β * ∏ s, (θs s).meas T) (a b : ι → R) :
    θ'.eul (x.res le) (T.S \ (x.T.S ∪ primes L' Q')) * form (θ'.lead (x.res le) Q') (a ∘ π) (b ∘ π) =
      x.f (lower l β) * ∏ s, (θs s).eul x (T.S \ (x.T.S ∪ primes L Q)) * form ((θs s).lead x Q) a b := by
  obtain ⟨F, F0, F1, F2⟩ : ∃ F : Rg B Λ T →+* PowerSeries R, (∀ r, (F r).constantCoeff = x.f (lower l r)) ∧
      (∀ i, F ((Fam.edge B L T.S).univ Λ (cl L T.S (Q i).τ)) = 1 + PowerSeries.C (a i) * PowerSeries.X) ∧
      ∀ i, F ((Fam.edge B L T.S).univ Λ (cl L T.S (Q i).φ)) = 1 - PowerSeries.C (b i) * PowerSeries.X :=
    (t.toLead.exists_arc subset_rfl f a b).imp fun _ h => ⟨h.const, h.tau, h.phi⟩
  have m (i) : (Q i).w ∈ T.S := f.le (Lead.mem_plus i)
  choose c c1 c2 using fun s => (ts s).expands l m
  obtain ⟨d, d1, d2⟩ := t'.expands (T := T.res le) l fun k => by obtain ⟨g, hg, e⟩ := hQ k; rw [e]; exact T.level.stable g hg _ (m _)
  have nm {g} (hg : g ∈ L'.toSubgroup) : KuriharaNumbers.norm T le ((Fam.edge B L' (T.res le).S).univ Λ (cl L' _ g)).1 = ((Fam.edge B L T.S).univ Λ (cl L T.S g)).1 := by
    rw [Edge.coe_univ, Edge.map_algebraMap, Iwasawa.mapCoeff_id, Iwasawa.push_of, Cl.map_cl _ _ hg]; rfl
  have cj (k) : cl L T.S (Q' k).τ = cl L T.S (Q (π k)).τ ∧ cl L T.S (Q' k).φ = cl L T.S (Q (π k)).φ := by
    obtain ⟨g, hg, e⟩ := hQ k; rw [e]; exact ⟨System.cl_conj hg _, System.cl_conj hg _⟩
  have ev {σ : Type} [Fintype σ] [DecidableEq σ] (a b : σ → R) (c : Finset σ → PowerSeries R) :
      form c (fun i => PowerSeries.C (a i) * PowerSeries.X) (fun i => PowerSeries.C (b i) * PowerSeries.X) =
        PowerSeries.X ^ Fintype.card σ * form c (fun i => PowerSeries.C (a i)) fun i => PowerSeries.C (b i) := by
    simp only [mul_comm _ PowerSeries.X, form_smul]
  replace h := map_dvd F h
  rw [map_natCast, ← map_natCast PowerSeries.C, hp, map_zero, zero_dvd_iff, map_sub, sub_eq_zero, d1] at h
  simp only [c1, map_mul, map_prod, map_form, map_sub, map_one, nm (t'.new.deep _).isTau.1.2, nm (t'.new.deep _).isFrob.1, cj, F1, F2,
    add_sub_cancel_left, sub_sub_cancel, ev] at h
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, ← hn, mul_left_comm] at h
  have := congrArg PowerSeries.constantCoeff (PowerSeries.X_pow_mul_cancel h)
  simp only [map_mul, map_prod, map_form, F0, c2, PowerSeries.constantCoeff_C] at this
  simp only [mul_form]
  refine Eq.trans (congrArg (form · (a ∘ π) (b ∘ π)) (funext fun J => ?_)) this
  refine (d2 J).symm.trans (congrArg x.f ?_)
  refine (Lead.map_map _ _ (Fam.isHom_map B le (show x.T.S ⊆ (T.res le).S from l)) ?_ _).trans (Lead.map_map _ _ _ ?_ _).symm <;>
    refine (toCl_surjective _ _).forall.2 fun g => ?_ <;> simp only [← cl_coe, Cl.map_cl _ _ g.2, System.map_cl]

end Thru
end ArtinSoluble.L.KuriharaNumbers.Sys
