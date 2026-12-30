import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ultrapowers.CompletedUltrapower
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompleteNoetherian
import Gln.ArtinConjecture.SolubleLayers.Algebra.Analysis.Ultrapower
noncomputable section
namespace ArtinSoluble.UltraRing
open Filter IsLocalRing Topology
variable {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]

def map (f : A →+* B) [IsLocalHom f] : UltraRing A →+* UltraRing B :=
  Ideal.Quotient.lift (null A) (mk.comp (f.compLeft ℕ)) fun _ h => mk_eq_zero.2 fun n => (h n).mono fun _ hm =>
    Iwasawa.pow_le_comap (Ideal.map_le_iff_le_comap.2 fun a => map_nonunit f a) n hm

@[simp] theorem map_mk (f : A →+* B) [IsLocalHom f] (a : ℕ → A) : map f (mk a) = mk fun m => f (a m) := rfl
@[simp] theorem map_algebraMap (f : A →+* B) [IsLocalHom f] (a : A) : map f (algebraMap A _ a) = algebraMap B _ (f a) := rfl
instance (f : A →+* B) [IsLocalHom f] : IsLocalHom (map f) := ⟨mk_surjective.forall.2 fun a => by simp [isUnit_mk]⟩

variable [IsNoetherianRing A]

instance isNoetherianRing : IsNoetherianRing (UltraRing A) :=
  have : IsNoetherianRing (UltraRing A ⧸ maximalIdeal (UltraRing A)) := inferInstanceAs (IsNoetherianRing (ResidueField (UltraRing A)))
  CA.isNoetherianRing_of_isAdicComplete (maximalIdeal (UltraRing A)) (by
    rw [maximalIdeal_eq]; exact Ideal.FG.map (IsNoetherian.noetherian _) _)

instance flat : Module.Flat A (UltraRing A) := .of_forall_isTrivialRelation fun {l f x} h => by
  obtain ⟨x, rfl⟩ := mk_surjective.comp_left x
  have sm : ∀ (c : A) (a : ℕ → A), c • mk a = mk (c • a) := fun c a => by
    rw [Algebra.smul_def, algebraMap_eq, ← map_mul]; rfl
  simp only [Function.comp, sm, ← map_sum, mk_eq_zero] at h
  let φ := Fintype.linearCombination A f
  have hφ : ∀ c, φ c = ∑ i, f i * c i := fun c => by simp [φ, Fintype.linearCombination_apply, mul_comm]
  obtain ⟨k, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (LinearMap.ker φ))
  obtain ⟨r, hr⟩ := (maximalIdeal A).exists_pow_inf_eq_pow_smul (Submodule.span A (Set.range f))
  obtain ⟨y, hy⟩ := Cheb.saturation (fun n m (y : Fin k → A) => ∀ i, x i m - ∑ j, g j i * y j ∈ maximalIdeal A ^ n)
    fun n => (h (n + r)).mono fun m hm => by
      have := Submodule.smul_mono le_rfl inf_le_right ((hr (n + r) (by omega)).le (x := φ fun i => x i m)
        ⟨by simpa [hφ] using hm, (Submodule.mem_span_range_iff_exists_fun A).2 ⟨_, rfl⟩⟩)
      obtain ⟨d, hd, e⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ f _).1 this
      rw [Finsupp.sum_fintype _ _ (by simp)] at e
      obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun A).1
        (hg.ge (x := (fun i => x i m) - ⇑d) (LinearMap.sub_mem_ker_iff.2 e.symm))
      refine ⟨y, fun n' hn i => ?_⟩
      rw [show ∑ j, g j i * y j = x i m - d i by simpa [mul_comm] using congrFun hy i, sub_sub_cancel]
      exact Ideal.pow_le_pow_right (by omega) (hd i)
  refine ⟨k, fun i j => g j i, fun j => mk fun m => y m j, fun i => ?_,
    fun j => (hφ _).symm.trans (hg.le (Submodule.subset_span ⟨j, rfl⟩))⟩
  rw [← sub_eq_zero]
  simp only [Function.comp, sm, ← map_sum, ← map_sub, mk_eq_zero]
  exact fun n => (hy n).mono fun m hm => by simpa using hm i

instance faithfullyFlat : Module.FaithfullyFlat A (UltraRing A) := .of_flat_of_isLocalHom

theorem exists_toUltra {F : Type} [NormedField F] [IsUltrametricDist F] (f : ℕ → A →+* F) {r : ℝ} (hr : r < 1)
    (h1 : ∀ m a, ‖f m a‖ ≤ 1) (h : ∀ m, ∀ a ∈ maximalIdeal A, ‖f m a‖ ≤ r) :
    ∃ x : UltraRing A →+* Ultra F, (∀ a, Ultra.HasLim (fun m => f m (a m)) (x (mk a))) ∧
      ∀ a ∈ maximalIdeal _, ‖x a‖ ≤ r := by
  have pw : ∀ m n, ∀ a ∈ maximalIdeal A ^ n, ‖f m a‖ ≤ r ^ n := fun m n => by
    induction n with
    | zero => simpa using h1 m
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact fun a ha => Submodule.mul_induction_on ha
        (fun a ha b hb => by rw [map_mul]; exact norm_mul_le_of_le (ih a ha) (h m b hb))
        fun a b ha hb => by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  let y : (ℕ → A) →+* Ultra F := Ultra.mk.comp ((RingHom.pi fun m => (f m).comp (Pi.evalRingHom _ m)).codRestrict
    (Ultra.bdd F) fun a => ⟨1, .of_forall fun m => h1 m _⟩)
  have hy : ∀ a, Ultra.HasLim (fun m => f m (a m)) (y a) := fun a => ⟨⟨1, .of_forall fun m => h1 m _⟩, rfl⟩
  refine ⟨Ideal.Quotient.lift (null A) y fun a ha => (hy a).unique (Ultra.hasLim_zero_iff.2 ?_), hy,
    mk_surjective.forall.2 fun a ha => (hy a).norm_le ((mk_mem_maximalIdeal.1 ha).mono fun m => h m _)⟩
  refine Metric.tendsto_nhds.2 fun e he => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he hr
  exact (ha n).mono fun m hm => by simpa using (pw m n _ hm).trans_lt hn

end ArtinSoluble.UltraRing
