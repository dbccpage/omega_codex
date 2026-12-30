import Gln.ArtinConjecture.AllFields.CharacterSpaces.InductionStep
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Algebra
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
namespace ArtinAllFields.CyclicPatchedModules.SuccessiveStalks
open IsLocalRing Ideal Common
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {g : A →+* B} {V : Ideal B} {I J K 𝔟 X : Ideal A}

section
variable (fl : ((Ideal.Quotient.mk V).comp g).Flat)
include fl
theorem flat_mem {a : A} (h : ∀ x, a * x ∈ I → x ∈ J) {y} (k : g a * y ∈ V ⊔ I.map g) : y ∈ V ⊔ J.map g := by
  let _ := ((Ideal.Quotient.mk V).comp g).toAlgebra
  have : Module.Flat A (B ⧸ V) := fl
  exact Smooth.mk_mem.1 (ArtinSoluble.FlatColon.mem (C := B ⧸ V) h (Smooth.mk_mem.2 k))

theorem flat_quot (I : Ideal A) : ∃ f : A ⧸ I →+* B ⧸ V ⊔ I.map g, f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp g ∧ f.Flat := by
  refine (EisensteinContinuation₃.Sh.flat_base fl (q := Ideal.Quotient.mk I) (r := Quotient.factor (le_sup_left (b := I.map g))) Ideal.Quotient.mk_surjective (Quotient.factor_surjective _) ?_).imp fun f h => ⟨RingHom.ext h.1, h.2⟩
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [mk_ker, Smooth.mk_mem, RingHom.mem_ker, Quotient.factor_mk, Quotient.eq_zero_iff_mem]

theorem sheet_up [IsNoetherianRing A] (h : IsSheet I K 𝔟 X) (reg : IsRegularLocalRing (B ⧸ V ⊔ X.map g)) : IsSheet (V ⊔ I.map g) (V ⊔ K.map g) (𝔟.map g) (V ⊔ X.map g) := by
  refine ⟨sup_le_sup_left (map_mono h.le) _, reg, h.agree.imp fun k le => ?_, fun le => h.off fun b m => not_not.1 fun n => ?_, fun y m k => ?_⟩
  · rw [Ideal.mul_sup, ← Ideal.map_pow, ← Ideal.map_mul]; exact sup_le_sup (mul_le_inf.trans inf_le_right) (map_mono le)
  · exact (isPrime_of_regular reg).one_notMem (flat_mem fl (fun _ k => ((isPrime_of_regular h.regular).mem_or_mem k).resolve_left n) (mul_mem_right _ _ (le (mem_map_of_mem g m))))
  let _ := ((Ideal.Quotient.mk V).comp g).toAlgebra
  have : Module.Flat A (B ⧸ V) := fl
  exact Smooth.mk_mem.1 (h.apart.flat (B := B ⧸ V) (Smooth.mk_mem.2 m) fun a m => Smooth.mk_mem.2 (k _ (mem_sup_right (mem_map_of_mem g m))))

theorem flat_comp {f : B →+* C} (h : f.Flat) : ((Ideal.Quotient.mk (V.map f)).comp (f.comp g)).Flat := by
  obtain ⟨u, e, h⟩ := EisensteinContinuation₃.Sh.flat_base h (q := Ideal.Quotient.mk V) (r := Ideal.Quotient.mk (V.map f)) Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective (by rw [mk_ker, mk_ker])
  convert fl.comp h using 1; exact RingHom.ext fun _ => (e _).symm
end

variable [IsLocalRing A] (sm : Smooth g V)
include sm

theorem map_mem_sup_map_iff_of_smooth {a : A} : g a ∈ V ⊔ I.map g ↔ a ∈ I := ⟨fun h => not_not.1 fun n => (isPrime_of_regular sm.fibre).one_notMem
  (flat_mem sm.flat (I := I) (J := maximalIdeal A) (a := a) (fun _ m u => n ((mul_unit_mem_iff_mem _ u).1 m)) (mul_mem_right _ _ h)), fun m => mem_sup_right (mem_map_of_mem g m)⟩

theorem smooth_comp₃ [IsLocalRing B] [IsNoetherianRing B] [IsLocalRing C] [IsNoetherianRing C] {f : B →+* C} {W} (h : Smooth f W) : Smooth (f.comp g) (W ⊔ V.map f) := by
  obtain ⟨u, e, fl⟩ := flat_quot h.flat V
  constructor
  · rw [← RingHom.comp_assoc, ← e]; exact sm.flat.comp fl
  · rw [sup_assoc, ← map_map, ← Ideal.map_sup]; exact h.regular sm.fibre

variable [IsNoetherianRing A] [IsLocalRing B] [IsNoetherianRing B]

theorem quotient_cohenMacaulay_regular_of_smooth (ne : I ≠ ⊤) : (IsCM (A ⧸ I) → IsCM (B ⧸ V ⊔ I.map g)) ∧ (IsRegularLocalRing (B ⧸ V ⊔ I.map g) → IsRegularLocalRing (A ⧸ I)) := by
  obtain ⟨f, e, fl⟩ := flat_quot sm.flat I
  have := isLocalRing_quot ne
  have := isLocalRing_quot (X := V ⊔ I.map g) (by rwa [Ne, eq_top_iff_one, ← map_one g, map_mem_sup_map_iff_of_smooth sm, ← eq_top_iff_one])
  have reg : IsRegularLocalRing (_ ⧸ (maximalIdeal _).map f) := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, map_map, e, ← map_map]
    have := sm.fibre
    rw [← sup_of_le_right (map_mono (f := g) (le_maximalIdeal ne)), ← sup_assoc] at this
    exact .of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup _ _).symm
  have lo : IsLocalHom f := ((local_hom_TFAE f).out 1 3).2 (le_maximalIdeal (isPrime_of_regular reg).ne_top)
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra (A ⧸ I) (B ⧸ V ⊔ I.map g), algebraMap _ _ = f := ⟨f.toAlgebra, rfl⟩
  have := RingHom.flat_algebraMap_iff.1 fl
  exact ⟨fun h => (IsCM.iff_flat (A ⧸ I) _).2 ⟨h, ArtinAllFields.RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ _⟩, fun _ => ArtinAllFields.RegularLocalRings.of_flat (A ⧸ I) (B ⧸ V ⊔ I.map g)⟩

theorem sheet_down {Y} (h : IsSheet (V ⊔ I.map g) (V ⊔ K.map g) (𝔟.map g) Y) : ∃ X, IsSheet I K 𝔟 X ∧ Y = V ⊔ X.map g := by
  obtain ⟨k, hk⟩ := h.agree
  rw [← Ideal.map_pow] at hk
  obtain ⟨b, hb, n⟩ := SetLike.not_le_iff_exists.1 (mt map_le_of_le_comap h.off)
  have pr := isPrime_of_regular h.regular
  obtain ⟨X, rfl⟩ : ∃ X : Ideal A, Y = V ⊔ X.map g := by
    refine ⟨Y.comap g, le_antisymm (fun y m => flat_mem sm.flat (I := I) (a := b ^ k) (fun x m => ?_) (h.apart _ (mul_mem_left _ _ m) fun c hc => ?_)) (sup_le (le_sup_left.trans h.le) map_comap_le)⟩
    · have := h.le ((map_mem_sup_map_iff_of_smooth sm).2 m)
      rw [_root_.map_mul, _root_.map_pow] at this
      exact (pr.mem_or_mem this).resolve_left fun m => n (pr.mem_of_pow_mem _ m)
    · rw [← mul_assoc]; exact mul_mem_right _ _ (hk (mul_mem_mul_rev (mem_map_of_mem g (pow_mem_pow hb k)) hc))
  replace n := mt (map_mem_sup_map_iff_of_smooth sm).2 n
  refine ⟨X, ⟨fun a m => (map_mem_sup_map_iff_of_smooth sm).1 (h.le ((map_mem_sup_map_iff_of_smooth sm).2 m)), (quotient_cohenMacaulay_regular_of_smooth sm (by rintro rfl; exact n trivial)).2 h.regular,
    ⟨k, mul_le.2 fun x hx y hy => (map_mem_sup_map_iff_of_smooth sm).1 (g.map_mul x y ▸ hk (mul_mem_mul (mem_map_of_mem g hx) ((map_mem_sup_map_iff_of_smooth sm).2 hy)))⟩, fun le => n (le hb),
    fun a m H => (map_mem_sup_map_iff_of_smooth sm).1 (h.apart _ ((map_mem_sup_map_iff_of_smooth sm).2 m) fun c hc => ?_)⟩, rfl⟩
  have : V ⊔ K.map g ≤ (V ⊔ I.map g).colon {g a} := sup_le (le_sup_left.trans le_colon) <| map_le_of_le_comap fun x m => by
    rw [mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, ← g.map_mul, map_mem_sup_map_iff_of_smooth sm]; exact H x m
  exact Submodule.mem_colon_singleton.1 (this hc)

end ArtinAllFields.CyclicPatchedModules.SuccessiveStalks
