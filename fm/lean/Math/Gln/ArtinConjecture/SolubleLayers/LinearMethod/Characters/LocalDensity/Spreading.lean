import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalDensity.CommutatorForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalDensity.CorrectedForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.IdentityTheorem
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
open Filter Topology IsLocalRing
noncomputable section
namespace ArtinSoluble.L.CharacterCase.DL
open Blk hiding Over
open C.Gal (val)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {F G Λ α Γ : Type} [Fintype α] [DecidableEq α]
  [NormedField F] [NormedAlgebra (PadicAlgCl p) F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ]
  {ι : Λ →+* F} {π : K.fixingSubgroup →ₜ* G} {E : Edge p G}

variable (ι) in
def Pol (Z : Chars G F → (α → Γ →₀ F) → F) : Prop :=
  ∀ (X : Type) (S : Subalgebra F (X → F)) (χ : X → Chars G F) (c : X → α → Γ →₀ F), (∀ a, (fun t => ev ι a (χ t)) ∈ S) → Over S c → (fun t => Z (χ t) (c t)) ∈ S

variable (pt : IsPoint ι)
include pt

theorem cocycle_evHom_of_mem_cocycleFam {z : K.fixingSubgroup → Iwasawa Λ G} (h : (fun g _ => z g) ∈ (locUniv Λ π).cocycleFam (Iwasawa Λ G) ∅ (Iwasawa Λ G)) (χ : Chars G F) :
    Coc (χ.comp π) fun g => pt.evHom χ (z g) := by
  obtain ⟨mul, cont, -⟩ := h
  refine ⟨Metric.continuous_iff'.2 fun g ε ε0 => ?_, fun g h => ?_⟩
  · obtain ⟨M, ρ, ρ0, ρ1, b⟩ := pt.isPoint_evHom χ
    obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0 ρ1).const_mul M).eventually_lt_const (by simpa using ε0)).exists
    filter_upwards [isCont_iff_of_finite.1 cont n g] with h m
    rw [dist_eq_norm, ← map_sub]
    refine (b n _ ?_).trans_lt hn
    simpa [ringJacobson_eq_maximalIdeal] using Submodule.smul_top_le_comap_smul_top _ (LinearMap.proj ()) m
  have : z (g * h) = z g + Iwasawa.of Λ (π g) * z h := (congrFun (mul g h) ()).trans (by simp [Matrix.mulVec, locUniv])
  simp only [this, map_add, map_mul]; simp only [pt.evHom_apply, ev_of (p := p)]; rfl

variable (E) in
theorem exists_alg (τ : Type) (z : Roots p F) (η : Chars G F) : ∃ S : Subalgebra F (Chars G F × (τ → F) → F), (∀ a, (ev ι a ·.1) ∈ S) ∧
    (∀ x : E.𝔸 Λ, x.IsOver → (E.val ι x ·.1) ∈ S) ∧ (∀ i, (·.2 i) ∈ S) ∧
    ∀ f ∈ S, (∀ ξ, IsOfFinOrder ξ → ∃ᶠ n in atTop, ∀ M, f (E.θ z n * (η * ξ), M) = 0) → ∀ᶠ χ in E.near F, ∀ M, f (χ, M) = 0 := by
  obtain ⟨e, he⟩ : ∃ e : Chars G F → E.valAlg F ι →+* F, ∀ χ f, e χ f = f.1 χ := ⟨fun χ => (Pi.evalRingHom _ χ).comp (E.valAlg F ι).val.toRingHom, fun _ _ => rfl⟩
  have mem (x : E.𝔸 Λ) (h : x.IsOver) : E.val ι x ∈ E.valAlg F ι := Algebra.subset_adjoin ⟨x, 1, h, by simp only [one_mul]⟩
  refine ⟨{ carrier := {f | ∃ P : MvPolynomial τ (E.valAlg F ι), ∀ᶠ χ in E.near F, ∀ M, f (χ, M) = P.eval₂ (e χ) M}
            add_mem' := fun ⟨P, h⟩ ⟨Q, k⟩ => ⟨P + Q, (h.and k).mono fun _ h M => by simp [h.1, h.2]⟩
            mul_mem' := fun ⟨P, h⟩ ⟨Q, k⟩ => ⟨P * Q, (h.and k).mono fun _ h M => by simp [h.1, h.2]⟩
            algebraMap_mem' := fun a => ⟨.C (algebraMap F _ a), by simp [he]⟩ },
    fun a => ⟨.C ⟨_, mem _ ((Bdry.dagger _ _).algebraMap_mem a)⟩, (E.val_algebraMap pt).mono fun χ h => by simp [he, h]⟩,
    fun x h => ⟨.C ⟨_, mem x h⟩, by simp [he]⟩, fun i => ⟨.X i, by simp⟩, fun f ⟨P, h⟩ k => ?_⟩
  have this (m) : ∀ᶠ χ in E.near F, (P.coeff m).1 χ = 0 := E.eventually_eq_zero pt z (P.coeff m).2 η fun ξ fin =>
    ((k ξ fin).and_eventually ((E.tendsto_θ_mul z (η * ξ)).eventually h)).mono fun n h => by
      rw [← he, ← MvPolynomial.coeff_map, MvPolynomial.funext (p := P.map (e (E.θ z n * (η * ξ)))) (q := 0) fun M => by simp [← h.2, h.1]]; rfl
  filter_upwards [h, P.support.eventually_all.2 fun m _ => this m] with χ h k M
  rw [h, MvPolynomial.eval₂_eq]; exact Finset.sum_eq_zero fun m hm => by rw [he, k m hm, zero_mul]

set_option maxHeartbeats 400000 in
theorem spread (hp : p ≠ 2) {Fr : Frame K} {D : Bd Fr} (loc : IsLocal E (onUnits π)) {j : Unr p →+* Λ} (Y : Halves D E π j)
    (hj : ∀ a, ι (j a) = algebraMap (PadicAlgCl p) F a) {t} (e : α ≃ cmType K t) {Z : Chars G F → (α → commutator K.fixingSubgroup →₀ F) → F} (pol : Pol ι Z)
    (η : Chars G F) (hZ : ∀ χ, IsOfFinOrder (χ / η) → ∀ δ V, IsVal (δ := δ) (χ.comp π) V →
      (∀ i, Pos δ (e i).1) ∧ ∀ c : α → _, (∀ i l, val (c i) (V (Fr.exp δ (e l).1)) = 0) → Z χ c = 0) (c b) :
    ∀ᶠ χ : Chars G F in E.near F, ∀ δ V, IsVal (δ := δ) (χ.comp π) V → ∀ x : α → H δ, (∀ i, x i ∈ Submodule.span F (D.h δ '' cmType K t)) →
      Z χ (cut c b fun i => V (x i)) = 0 := by
  obtain ⟨z⟩ : Nonempty (Roots p F) := inferInstance
  obtain ⟨S, evS, valS, varS, ident⟩ := exists_alg E pt (α × α) z η
  obtain ⟨y, yS, hy⟩ : ∃ y : Chars G F → α → commutator K.fixingSubgroup → F, (∀ i g, (y ·.1 i g) ∈ S) ∧
      ∀ᶠ χ : Chars G F in E.near F, ∀ δ V, IsVal (δ := δ) (χ.comp π) V → ∀ i, V (D.h δ (e i).1) = y χ i := by
    refine ⟨fun χ i g => ∑ l, E.val ι (Y.m (e i).1 l) χ * ev ι (Y.z l g.1) χ, fun i g => ?_, (Y.val F ι pt hj).mono fun χ h δ V v i => ?_⟩
    · rw [← Finset.sum_fn]; exact S.sum_mem fun l _ => S.mul_mem (valS _ (Y.over_m _ _)) (evS _)
    rw [← h δ fun u => by rw [v.eq]; rfl]
    have k (l) : Coc (χ.comp π) fun g => ev ι (Y.z l g) χ := cocycle_evHom_of_mem_cocycleFam pt (Y.memCocycleFam l) χ
    refine v.val _ ⟨continuous_finset_sum _ fun l _ => continuous_const.mul (k l).1, fun g h => ?_⟩
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by linear_combination E.val ι (Y.m (e i).1 l) χ * (k l).2 g h
  have m := pol _ S Prod.fst _ evS (over_cut c b (x := fun t l => ∑ i, t.2 (i, l) • y t.1 i) fun l g => by
    simp only [Finset.sum_apply]; rw [← Finset.sum_fn]; exact S.sum_mem fun i _ => S.mul_mem (varS _) (yS i g))
  refine ((ident _ m fun ξ fin => ?_).and hy).mono fun χ h δ V v x hx => ?_
  · refine (((loc.level hp z (1 : Kˣ →ₜ* Fˣ) (by simp [tOf]) D.c).frequently (η * ξ)).and_eventually
      ((E.tendsto_θ_mul z (η * ξ)).eventually hy)).mono fun n ⟨⟨even, lev⟩, hy⟩ M => ?_
    have o : IsOfFinOrder (E.θ z n * (η * ξ) / η) := by rw [mul_div_assoc, mul_div_cancel_left]; exact (E.isOfFinOrder_θ z n).mul fin
    generalize E.θ z n * (η * ξ) = χ at *
    obtain ⟨δ, V, v⟩ : ∃ δ V, IsVal (δ := δ) (χ.comp π) V := ⟨_, exists_isVal rfl⟩
    obtain ⟨pos, van⟩ := hZ χ o δ V v
    obtain ⟨n, rfl⟩ := even.two_dvd
    obtain ⟨near, lev⟩ := lev δ fun u _ => by rw [v.eq]; exact (mul_one _).symm
    obtain ⟨μ, h⟩ := D.exp_eq (t := t) near lev fun σ m => by simpa only [e.apply_symm_apply] using pos (e.symm ⟨σ, m⟩)
    obtain ⟨A, -, hA⟩ := h (f := .id F) δ continuous_id (fun _ => rfl) fun _ _ => rfl
    refine van _ fun i l => ?_
    rw [hA, ← e.sum_comp, val_eq_valLinearMap, map_sum, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [V.map_smul, LinearMap.map_smul, hy δ V v]
    exact smul_eq_zero_of_right _ (congrFun₂ (cut_kill c b (y χ) fun i l => M (i, l)) i k)
  have this (l) : x l ∈ Submodule.span F (Set.range fun i => D.h δ (e i).1) :=
    Submodule.span_mono (by rintro _ ⟨σ, m, rfl⟩; exact Set.mem_range.2 ⟨e.symm ⟨σ, m⟩, by rw [e.apply_symm_apply]⟩) (hx l)
  choose M hM using fun l => (Submodule.mem_span_range_iff_exists_fun F).1 (this l)
  simp only [← hM, map_sum, V.map_smul, h.2 δ V v]
  exact h.1 fun x => M x.2 x.1

end ArtinSoluble.L.CharacterCase.DL
