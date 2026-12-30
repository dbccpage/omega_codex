import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.GaloisSequence
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElement
noncomputable section
namespace ArtinAllFields.EF.MC.DeterminantLimit
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : Fld E} {S T : K.Lev} {S' T' : ℕ → K.Lev} (hK : IsFixedField K.G) (st : Stages S S')

namespace GaloisLimit
variable {P G Q A X ι : Type} [CommRing P] [IsLocalRing P] [CommGroup Q] [CommRing A] {k : ℕ}

def red (k : ℕ) : MonoidAlgebra P Q →+* MonoidAlgebra (P ⧸ maximalIdeal P ^ k) Q := MonoidAlgebra.mapRingHom Q (Ideal.Quotient.mk _)

theorem red_eq {x y : MonoidAlgebra P Q} : red k x = red k y ↔ ∀ g, x.coeff g - y.coeff g ∈ maximalIdeal P ^ k := by
  simp [red, MonoidAlgebra.ext_iff, Finsupp.ext_iff, Ideal.Quotient.eq]

theorem red_zero {a} (h : a ∈ maximalIdeal P ^ k) : red k (algebraMap P (MonoidAlgebra P Q) a) = 0 := by
  simp [red, Ideal.Quotient.eq_zero_iff_mem.2 h]

theorem red_surj [Finite Q] : Function.Surjective (red (P := P) (Q := Q) k) := fun x => by
  choose a h using fun g => Ideal.Quotient.mk_surjective (x.coeff g)
  exact ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm a), by ext; simp [red, h]⟩

theorem red_lim [IsNoetherianRing P] [Finite Q] {x y : ℕ → MonoidAlgebra P Q} :
    red k (UltraRing.mkGroupRing x) = red k (UltraRing.mkGroupRing y) ↔ ∀ᶠ m in NatHyperfilter, red k (x m) = red k (y m) := by
  simp only [red_eq, UltraRing.coeff_mkGroupRing, ← map_sub, UltraRing.mk_mem_pow, eventually_all, Pi.sub_apply]

theorem nice [Fintype ι] [DecidableEq ι] {Λ : Type} [CommRing Λ] {ρ : MatRep K.G ι Λ} {X} (h : ρ.IsRep Λ X) {φ : Λ →+* A}
    (nil : ∃ k : ℕ, ∀ a ∈ Ring.jacobson Λ ^ k, φ a = 0) : Nice X (ρ.map φ) := by
  obtain ⟨k, nil⟩ := nil
  algebraize [φ]
  exact ⟨(h.cont.base A).isCont.isLocallyConstant (n := k) fun a m x => smul_eq_zero_of_left (nil a m) x, (h.base A).unr⟩

variable [PComplete p P] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
include p

theorem nil {U : OpenSubgroup G} (f : Level P U →ₐ[P] MonoidAlgebra P Q) : ∃ n : ℕ, ∀ a ∈ Ring.jacobson (Iwasawa P G) ^ n, red k (f (proj U a)) = 0 := by
  obtain ⟨n, h⟩ := exists_pow_le (PComplete.mem_maximalIdeal p P) U
  refine ⟨n * k, fun a m => ?_⟩
  rw [ringJacobson_eq_maximalIdeal, Iwasawa.maximalIdeal_eq, pow_mul] at m
  have := pow_le_comap h k m
  rw [← Ideal.map_pow] at this
  exact (Ideal.map_le_iff_le_comap (K := RingHom.ker ((red k).comp f.toRingHom))).2 (fun x m => (congrArg (red k) (f.commutes x)).trans (red_zero m)) this

theorem krull [IsNoetherianRing P] [Fintype X] {v w : X → Iwasawa P G}
    (h : ∀ k (U : OpenSubgroup G), ∃ a : Level P U, ∀ i, red k (proj U (v i)) = red k (a * proj U (w i))) : ∃ a, ∀ i, v i = a * w i := by
  classical
  suffices (Iwasawa P G ∙ w).mkQ v = 0 from
    (Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 this)).imp fun _ e => congrFun e.symm
  refine IsCont.krull (A := Iwasawa P G) Module.Finite.fg_top fun k => ?_
  obtain ⟨U, hU⟩ := adicCont_univChar G _ (PComplete.mem_maximalIdeal p P) k
  obtain ⟨a, e⟩ := (proj_surjective U).exists.1 (h k U)
  have le : (maximalIdeal P ^ k).map (algebraMap P _) ⊔ augIdeal P (U : Set G) ≤ adicIdeal G (maximalIdeal P) ^ k :=
    sup_le ((Ideal.map_pow ..).le.trans (Ideal.pow_right_mono le_sup_left k)) (augIdeal_le.2 hU)
  have : (Iwasawa P G ∙ w).mkQ v = (Iwasawa P G ∙ w).mkQ (v - a • w) :=
    (Submodule.Quotient.eq _).2 (Submodule.mem_span_singleton.2 ⟨a, (sub_sub_cancel ..).symm⟩)
  rw [this, pi_eq_sum_univ (v - a • w), map_sum, ringJacobson_eq_maximalIdeal, Iwasawa.maximalIdeal_eq]
  simp only [map_smul]
  exact sum_mem fun i _ => Submodule.smul_mem_smul (le (mem_sup_of_coeff_mem fun g => by simpa using red_eq.1 (e i) g)) trivial

theorem isDet (B : Base p) [B.Over K.G] [Fintype ι] [DecidableEq ι] {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ]
    {ρ : MatRep K.G ι Λ} (h : ρ.IsRep Λ S.set) {z} (m : z ∈ tames S) :
    ∃ Δ, IsGal (B := B) ρ S Δ ∧ IsDet (ρ.H1 Λ S.set (tames S)) (fun (g : Idx B K ι → K.G × ι) i => ((z, (g i).1 • z), (g i).2)) Δ :=
  let ⟨_, _, _, n, D, u, P, _⟩ := exists_isGal (B := B) h ⟨z, m⟩
  ⟨_, ⟨z, m, n, D, u, P, fun _ => rfl⟩, n, D, u, P, fun _ => rfl⟩

end GaloisLimit

open GaloisLimit in
theorem exists_isGal_lim {B : Base p} [B.Over K.G] {ι P : Type} [Fintype ι] [DecidableEq ι] [CommRing P] [IsCNL P] [PComplete p P]
    {ρ : MatRep K.G ι (Iwasawa P S.LevelClassGroup)} {ρ' : ∀ m, MatRep K.G ι (Iwasawa P (S' m).LevelClassGroup)} (h : MC.Small S ρ) (h' : ∀ᶠ m in NatHyperfilter, MC.Small (S' m) (ρ' m))
    (lim : ∀ (s : ℕ → GQ) i k, meas hK st (fun m => (ρ' m).extZero (ofAbsGaloisRat p (s m)) i k) = mapCoeff _ (algebraMap P _) (ρ.extZero (ofSeq p s) i k))
    (W : Finset (Idx B K ι → K.G × ι)) : ∃ (Δ : _) (Δ' : ∀ m, (Idx B K ι → K.G × ι) → Iwasawa P (S' m).LevelClassGroup) (u : _), IsUnit u ∧
      IsGal (B := B) ρ S Δ ∧ (∀ᶠ m in NatHyperfilter, IsGal (ρ' m) (S' m) (Δ' m)) ∧
      ∀ g ∈ W, meas hK st (Δ' · g) = u * mapCoeff _ (algebraMap P _) (Δ fun i => (g i).map (std hK) id) := by
  obtain ⟨n, v, R, R'⟩ := GaloisLimit.exists_reps hK st
  obtain ⟨o, -⟩ := R.surj _ h.tame.some_mem
  obtain ⟨Δ, gal, det⟩ := isDet B h.isRep (R.mem o)
  obtain ⟨Δ', hΔ⟩ := Filter.skolem.1 ((h'.and R').mono fun m k => isDet B k.1.isRep (k.2.mem o))
  have (U : OpenSubgroup S.LevelClassGroup) : DiscreteTopology (_ ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  obtain ⟨f, hf, nil'⟩ : ∃ f : ∀ (U : OpenSubgroup S.LevelClassGroup) m, Iwasawa P (S' m).LevelClassGroup →+* Level P U,
      (∀ θ U, proj U (meas hK st θ) = UltraRing.mkGroupRing fun m => f U m (θ m)) ∧
      ∀ k U m, ∃ n : ℕ, ∀ a ∈ Ring.jacobson (Iwasawa P (S' m).LevelClassGroup) ^ n, (red k).comp (f U m) a = 0 :=
    ⟨fun U m => (FixedSeq.toFin P ((fseq hK st).quo U m)).toRingHom, (fseq hK st).proj_measure, fun k U m => by
      obtain ⟨V, a, -, -, e⟩ := FixedSeq.toFin_eq (A := P) (G := (S' m).LevelClassGroup) ((fseq hK st).quo U m)
      exact (nil (p := p) (k := k) (U := V) (MonoidAlgebra.mapDomainAlgHom P P a)).imp fun _ h x m => (congrArg (red k) (e x)).trans (h x m)⟩
  have const (θ : Iwasawa P S.LevelClassGroup) (U) : proj U (mapCoeff _ (algebraMap P _) θ) = UltraRing.mkGroupRing fun _ => proj U θ := by
    ext; rw [coeff_proj_mapCoeff, UltraRing.coeff_mkGroupRing]; rfl
  have key (k) (U : OpenSubgroup S.LevelClassGroup) : ∀ᶠ m in NatHyperfilter, (∃ a : Level P U, ∀ g : W, red k (f U m (Δ' m g)) = red k (a * proj U (Δ fun i => (g.1 i).map (std hK) id))) ∧
      ∃ a : Level P U, ∀ g : W, red k (proj U (Δ fun i => (g.1 i).map (std hK) id)) = red k (a * f U m (Δ' m g)) := by
    let φ := (red k).comp (proj (A := P) U).toRingHom
    have nil : ∃ n : ℕ, ∀ a ∈ Ring.jacobson (Iwasawa P S.LevelClassGroup) ^ n, φ a = 0 := nil (p := p) (.id ..)
    have N := h'.mono fun m h => nice h.isRep (nil' k U m)
    obtain ⟨Q, _, _, q, q', ψ, ql, A, A'⟩ := exists_univ hK st (nice h.isRep nil) (fun s => by
      have (i j : ι) := congrArg (fun x => red k (proj U x)) (lim (fun m => toAbsoluteGalois p (s m)) i j)
      simp only [hf, const, red_lim, ← eventually_all] at this
      filter_upwards [this, N] with m e N
      erw [ρ.extZero_of_mem (GaloisLimit.seq hK s).2, (ρ' m).extZero_of_mem (std hK (s m)).2] at e
      exact (map_std hK st N _).symm.trans (Matrix.ext e)) N k
    have ch := red_zero (Q := _ ⧸ U.toSubgroup) (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p P) k)
    rw [← Nat.cast_pow, map_natCast, map_natCast] at ch
    have d := det.finite (primeSet S).1 ch φ A nil R fun _ _ => .rfl
    filter_upwards [A', R', hΔ, eventually_all.2 fun i => eventually_all.2 (stab_lim hK A.nice.1 ql (v i)),
      eventually_all.2 fun g : W => eventually_all.2 fun i => ql fun _ => (g.1 i).1] with m A' R' hΔ stab e
    have d' := hΔ.2.finite (primeSet (S' m)).1 ch _ A' (nil' k U m) R' stab
    simp only [map_mul]
    exact ⟨(red_surj.exists.1 (d.factor d')).imp fun _ h g => h _ g.1 (funext fun i => by rw [e g i]; rfl),
      (red_surj.exists.1 (d'.factor d)).imp fun _ h g => h g.1 _ (funext fun i => by rw [e g i]; rfl)⟩
  suffices ∃ u : (Iwasawa (UltraRing P) S.LevelClassGroup)ˣ, ∀ g : W,
      meas hK st (Δ' · g) = u.1 * mapCoeff _ (algebraMap P (UltraRing P)) (Δ fun i => (g.1 i).map (std hK) id) from
    this.elim fun u e => ⟨Δ, Δ', u, u.isUnit, gal, hΔ.mono fun _ => And.left, fun g m => e ⟨g, m⟩⟩
  refine DetForm.exists_unit ?_ ?_ <;> refine krull (p := p) fun k U => ?_
  on_goal 1 => obtain ⟨a, e⟩ := (eventually_and.1 (key k U)).1.choice
  on_goal 2 => obtain ⟨a, e⟩ := (eventually_and.1 (key k U)).2.choice
  all_goals exact ⟨UltraRing.mkGroupRing a, fun g => by rw [hf, const, ← map_mul, red_lim]; exact e.mono fun _ h => h g⟩

end ArtinAllFields.EF.MC.DeterminantLimit
