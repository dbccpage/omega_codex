import Gln.ArtinConjecture.AllFields.PatchedComplexes.RankOne.ProjectiveResolutions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.ChangeOfCoefficients
import Gln.ArtinConjecture.AllFields.Chains.ToCochainComplex
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
import Gln.ArtinConjecture.AllFields.Chains.Orbits
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Pat.RankOne₂
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.Ch
open ArtinSoluble.Z.K (map_cob cob_cons cob_map cob_smul cob_sum)
variable {R M G U V : Type} [CommRing R] [AddCommGroup M] [Module R M] [CommGroup G] [CommGroup U]

section
variable [DifferentialGrading M] (h : IsDifferentialGraded R M) {j k : ℤ}
def pr (k : ℤ) : M →ₗ[R] h.cx.X k := (h.part (-k)).codRestrict (h.term k) (h.part_mem _)
theorem val_proj_eq_part (x) : h.val k (pr h k x) = h.part (-k) x := rfl
theorem proj_val_eq_self (x) : pr h k (h.val k x) = x := h.val_injective (h.part_self (h.val_mem x))
theorem val_dif (e : j + 1 = k) (x) : h.val k (dif h.cx j k x) = d (h.val j x) := h.val_d e x
theorem differential_proj (e : j + 1 = k) (x) : dif h.cx j k (pr h j x) = pr h k (d x) :=
  h.val_injective (by rw [val_dif h e, val_proj_eq_part, val_proj_eq_part, h.d_part, show -j - 1 = -k by omega])
theorem cx_pos (l : k > 0) : Subsingleton (h.cx.X k) :=
  subsingleton_of_forall_eq 0 fun x => h.val_injective ((h.neg (-k) (by omega)).le (h.val_mem x))
end

theorem proj_stalk : Module.Projective R ((⊤ : Submodule R R) ⧸ (⊥ : Submodule R R).comap (⊤ : Submodule R R).subtype) :=
  .of_equiv ((Submodule.quotEquivOfEqBot _ (Submodule.ker_subtype ⊤)).trans (Submodule.topEquiv (R := R) (M := R))).symm

theorem eq_zero_of_aug {I : Ideal R} (f : R →+* ℤ) (le : I ≤ RingHom.ker f) {n : ℤ} (h : 0 = n • (1 : R ⧸ I)) : 0 = n := by
  simpa using congrArg (Ideal.Quotient.lift I f le) h

variable (G) in
abbrev groupRingAugmentationIdeal : Ideal (MonoidAlgebra ℤ G) := .span (Set.range fun g => MonoidAlgebra.of ℤ G g - 1)

section
open MonoidAlgebra (of)
attribute [-simp] MonoidAlgebra.of_apply
variable [MulAction G V]

variable (G V) in
@[simps] def bar : Sys (MonoidAlgebra ℤ G) G V (MonoidAlgebra ℤ G) := ⟨(· • ·), (of ℤ G · * ·), fun _ => ⊤, fun _ => ⊥⟩
variable (G) in
def bg (s : List V) : (bar G V).Ch := Sys.of _ s 1

@[simp] theorem bg_nil_eq_zero : bg G ([] : List V) = 0 := Sys.of_nil
theorem of_eq (s a) : (bar G V).of s a = a • bg G s := by simpa [bg] using ((bar G V).isCo_of.lin s).smul a 1 trivial
theorem of_smul_bg_map_smul (g : G) (s : List V) : of ℤ G g • bg G (s.map (g • ·)) = bg G s := by
  have := (bar G V).isCo_of.inv g s 1 trivial trivial
  rwa [bar_ρ, mul_one, of_eq] at this

theorem bar_chain_induction {P : (bar G V).Ch → Prop} (one : ∀ (n : ℤ) s, P (n • bg G s)) (add : ∀ x y, P x → P y → P (x + y)) (x) : P x := by
  refine Sys.Ch.ind (fun s a _ => ?_) add x
  rw [of_eq, ← one_zsmul (a • _)]
  refine MonoidAlgebra.induction_on (motive := fun a => ∀ n : ℤ, P (n • a • bg G s)) a (fun g n => ?_) (fun a b u v n => ?_) (fun m a u n => ?_) 1
  · rw [← of_smul_bg_map_smul g⁻¹, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]; exact one _ _
  · rw [add_smul, smul_add]; exact add _ _ (u n) (v n)
  · rw [smul_assoc, smul_smul]; exact u _

theorem exists_lift_barGenerator [Module (MonoidAlgebra ℤ G) M] (θ : List V → M) (nil : θ [] = 0) (inv : ∀ (g : G) s, of ℤ G g • θ (List.map (g • ·) s) = θ s) :
    ∃ F : (bar G V).Ch →ₗ[MonoidAlgebra ℤ G] M, ∀ s, F (bg G s) = θ s :=
  have : (bar G V).IsCo fun s a => a • θ s := ⟨by simp [nil], fun _ => ⟨by simp [add_smul], by simp [mul_smul]⟩, by simp,
    fun g s a _ _ => by rw [bar_ρ, mul_comm, mul_smul]; exact congrArg _ (inv g s)⟩
  ⟨_, fun _ => (this.desc_of trivial).trans (one_smul _ _)⟩

theorem exists_addMonoidHom_bg_eq (θ : List V → M) (nil : θ [] = 0) : ∃ F : (bar G V).Ch →+ M, ∀ s, F (bg G s) = θ s := by
  let ρ : Representation ℤ G (G → M) := ⟨⟨fun g => LinearMap.funLeft ℤ M (· / g), LinearMap.ext fun _ => funext fun _ => by simp⟩,
    fun _ _ => LinearMap.ext fun _ => funext fun _ => by simp [div_div]⟩
  let _ := Module.compHom (G → M) ρ.asAlgebraHom.toRingHom
  obtain ⟨F, e⟩ := exists_lift_barGenerator (G := G) (fun (s : List V) (g : G) => θ (s.map (g • ·))) (funext fun _ => nil) fun g s => by
    change ρ.asAlgebraHom (of ℤ G g) _ = _
    rw [ρ.asAlgebraHom_of]; ext; simp [ρ, Function.comp_def, smul_smul]
  exact ⟨(Pi.evalAddMonoidHom _ 1).comp F.toAddMonoidHom, fun s => by simp [e]⟩

variable (free : ∀ (g : G) (v : V), g • v = v → g = 1)
include free

theorem bar_valid : (bar G V).Valid :=
  ⟨one_smul G, mul_smul, free, fun g => ⟨mul_add _, fun _ _ => mul_left_comm _ _ _⟩, by simp, by simp [mul_assoc], by simp, by simp, by simp, by simp⟩

theorem d_barGenerator (s : List V) : d (bg G s) = cob (bg G) s := (bar_valid free).d_of trivial

set_option maxHeartbeats 500000 in
theorem bar_res (v : V) : ∃ ε : _ →ₗ[MonoidAlgebra ℤ G] _ ⧸ groupRingAugmentationIdeal G, IsRes (bar_valid free).isDifferentialGraded₂.cx ε := by
  have h := (bar_valid free).isDifferentialGraded₂
  obtain ⟨E, hE⟩ := exists_lift_barGenerator (G := G) (fun s : List V => if s.length = 1 then (1 : _ ⧸ groupRingAugmentationIdeal G) else 0) (by simp) fun g s => by
    have : Ideal.Quotient.mk (groupRingAugmentationIdeal G) (of ℤ G g) = 1 := Ideal.Quotient.eq.2 (Ideal.subset_span ⟨g, rfl⟩)
    simp [Algebra.smul_def, this]
  obtain ⟨H, hH⟩ := exists_addMonoidHom_bg_eq (G := G) (fun s : List V => if s = [] then 0 else bg G (v :: s)) (by simp)
  have Ed (x) : E (d x) = 0 := by
    induction x using bar_chain_induction with
    | add x y a b => simp [a, b]
    | one n s =>
      simp only [map_zsmul, d_barGenerator free, map_cob, hE]
      rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, s⟩⟩⟩ <;> simp [cob_cons]
  have K (x) : ∃ n : ℤ, x - d (H x) - H (d x) = n • bg G [v] := by
    induction x using bar_chain_induction with
    | add x y a b => obtain ⟨m, a⟩ := a; obtain ⟨n, b⟩ := b; exact ⟨m + n, by simp only [add_smul, ← a, ← b, map_add]; abel⟩
    | one n s =>
      refine ⟨if s.length = 1 then n else 0, ?_⟩
      simp only [map_zsmul, d_barGenerator free, map_cob, hH, ← smul_sub]
      rcases s with _ | ⟨a, _ | ⟨b, s⟩⟩ <;> simp [d_barGenerator free, cob_cons]
  have ex (j k) (e : j + 1 = k) (y) (a : dif h.cx k (k + 1) y = 0) (b : E (h.val k y) = 0) : ∃ z, dif h.cx j k z = y := by
    obtain ⟨n, q⟩ := K (h.val k y)
    rw [← val_dif h rfl, a, map_zero, map_zero, sub_zero] at q
    have z := congrArg E q
    rw [map_sub, b, Ed, sub_zero, map_zsmul, hE, if_pos List.length_singleton] at z
    obtain rfl := eq_zero_of_aug (MonoidAlgebra.lift ℤ ℤ G 1).toRingHom (Ideal.span_le.2 (by rintro _ ⟨g, rfl⟩; simp [MonoidAlgebra.of_apply])) z
    rw [zero_smul, sub_eq_zero] at q
    exact ⟨pr h j (H (h.val k y)), by rw [differential_proj h e, ← q, proj_val_eq_self]⟩
  have := (bar_valid free).projective fun s _ => proj_stalk (R := MonoidAlgebra ℤ G)
  refine ⟨E ∘ₗ h.val 0, fun k => .of_split (h.val k) (pr h k) (LinearMap.ext (proj_val_eq_self h)), fun _ => cx_pos h,
    fun j k e l y => ⟨fun a => ex j k e y a ?_, by rintro ⟨z, rfl⟩; exact dif_dif ..⟩,
    fun y => ⟨ex (-1) 0 rfl y ((cx_pos h (by omega)).elim _ _), by rintro ⟨z, rfl⟩; exact (congrArg E (val_dif h (j := -1) (k := 0) rfl z)).trans (Ed _)⟩, fun a => ?_⟩
  · exact Sys.mem_of_deg E (S := ⊥) (fun s a _ _ => by rw [of_eq, map_smul, hE, if_neg (by omega), smul_zero]; rfl) (h.val_mem y)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨a • pr h 0 (bg G [v]), ?_⟩
  rw [map_smul, LinearMap.comp_apply, val_proj_eq_part, h.part_self (x := bg G [v]) (Sys.of_mem rfl), hE]; simp [Algebra.smul_def]

variable [DifferentialGrading M] (h : IsDifferentialGraded R M) (f : MonoidAlgebra ℤ G →+* R) {P : Cx (MonoidAlgebra ℤ G)} {ε : P.X 0 →ₗ[MonoidAlgebra ℤ G] _ ⧸ groupRingAugmentationIdeal G}

structure IsGen (χ : G → R) (θ : List V → M) : Prop where
  nil : θ [] = 0
  move : ∀ (g : G) s, χ g • θ (List.map (g • ·) s) = θ s
  deg : ∀ s, θ s ∈ DifferentialGrading.X (s.length - 1)
  cl : ∀ s, d (θ s) = cob θ s

theorem exists_univ (res : IsRes P ε) (v : V) : ∃ (Q : Cx R) (e : ∀ k, List V → Q.X k) (π : Q ⟶ (OperatorCalculus.tens f).cx.obj P) (ι : _ ⟶ Q),
    Null ⊥ 0 (mat (𝟙 Q - π ≫ ι)) ∧ (∀ k, e k [] = 0) ∧ (∀ k (g : G) s, f (of ℤ G g) • e k (List.map (g • ·) s) = e k s) ∧
    (∀ k s, dif Q k (k + 1) (e k s) = cob (e (k + 1)) s) ∧
    ∀ θ : List V → M, IsGen (fun g => f (of ℤ G g)) θ → ∃ φ : Q ⟶ h.cx, ∀ k s, φ.f k (e k s) = pr h k (θ s) := by
  have B := (bar_valid free).isDifferentialGraded₂
  obtain ⟨ε', r⟩ := bar_res free v
  obtain ⟨π, ι, z⟩ := res.dom r
  let _ := f.toAlgebra
  let u (k) : B.cx.X k →ₛₗ[f] ((OperatorCalculus.tens f).cx.obj B.cx).X k := ⟨(TensorProduct.mk (MonoidAlgebra ℤ G) R (B.cx.X k) 1).toAddHom,
    (TensorProduct.mk (MonoidAlgebra ℤ G) R (B.cx.X k) 1).map_smul⟩
  refine ⟨_, fun k s => u k (pr B k (bg G s)), (OperatorCalculus.tens f).cx.map π, (OperatorCalculus.tens f).cx.map ι, ?_, fun k => by simp only [bg_nil_eq_zero, map_zero],
    fun k g s => by simp only [← of_smul_bg_map_smul g s, LinearMap.map_smulₛₗ, RingHom.id_apply], fun k s => ?_, fun θ g => ?_⟩
  · have := z.coeff (C := OperatorCalculus.tens f) Ideal.map_bot.le
    rwa [cmat_mat_eq_mat_map, Functor.map_sub, CategoryTheory.Functor.map_id, Functor.map_comp] at this
  · change u _ (dif B.cx k _ _) = _
    rw [differential_proj B rfl, d_barGenerator free, map_cob, map_cob]
  let _ := Module.compHom M f
  have : IsScalarTower (MonoidAlgebra ℤ G) R M := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨F, e⟩ := exists_lift_barGenerator θ g.nil g.move
  have c (x) : d (F x) = F (d x) := by
    induction x using bar_chain_induction with
    | add x y a b => simp [a, b]
    | one n s => simp only [map_zsmul, d_barGenerator free, map_cob, e, g.cl]
  have c (k) (x) : d ((F ∘ₗ B.val k).liftBaseChange R x) = (F ∘ₗ B.val _).liftBaseChange R ((dif B.cx k (k + 1)).baseChange R x) := by
    induction x with
    | zero => simp
    | add x y a b => simp [a, b]
    | tmul r x => simp [h.d_smul, c, val_dif]
  refine ⟨mkHom (fun k => pr h k ∘ₗ (F ∘ₗ B.val k).liftBaseChange R) fun k x => (differential_proj h rfl _).trans (congrArg _ (c k x)), fun k s => h.val_injective ?_⟩
  change h.part _ ((1 : R) • F (B.part _ (bg G s))) = h.part _ _
  rw [one_smul, B.part_apply _ (i := s.length - 1) (x := bg G s) (Sys.of_mem (by omega))]
  split_ifs with l
  · rw [e]
  rw [h.part_apply _ (g.deg s), if_neg l, map_zero, map_zero]
end

theorem dom_of_gen [MulAction U V] (free : ∀ (g : U) (v : V), g • v = v → g = 1) (v : V) [DifferentialGrading M] (h : IsDifferentialGraded R M) (f : MonoidAlgebra ℤ G →+* R)
    {P : Cx (MonoidAlgebra ℤ G)} {ε : P.X 0 →ₗ[MonoidAlgebra ℤ G] _ ⧸ groupRingAugmentationIdeal G} (res : IsRes P ε) (j : G →* U) (inj : Function.Injective j)
    [j.range.FiniteIndex] (un : IsUnit (j.range.index : R)) (χ : U →* R) (hf : ∀ g, f (.of ℤ G g) = χ (j g)) {C : Type} [Finite C]
    (θ : C → List V → M) (g : ∀ c, IsGen χ (θ c)) (ind : ∀ N : Submodule R M, (∀ c s, θ c s ∈ N) → ∀ x, x ∈ N)
    (lift : ∀ (W : Type) [AddCommGroup W] [Module R W] (η : C → List V → W), (∀ c, η c [] = 0) → (∀ (u : U) c s, χ u • η c (List.map (u • ·) s) = η c s) →
      ∃ F : M →ₗ[R] W, ∀ c s, F (θ c s) = η c s) : Dom ((OperatorCalculus.tens f).cx.obj P) h.cx := by
  classical
  let _ := MulAction.compHom V j
  have := Fintype.ofFinite C
  have := Fintype.ofFinite (U ⧸ j.range)
  obtain ⟨Q, e, π, ι, z, nil, mv, cl, H⟩ := exists_univ (fun g v e => (map_eq_one_iff j inj).1 (free _ v e)) h f res v
  simp only [hf] at mv H
  choose φ hφ using fun c => H (θ c) ⟨(g c).nil, fun x => (g c).move (j x), (g c).deg, (g c).cl⟩
  obtain ⟨w, hw⟩ := un.exists_left_inv
  let t (k) (s : List V) (x : U ⧸ j.range) := χ x.out • e k (s.map (x.out • ·))
  have T (k s) (u : U) : t k s u = χ u • e k (s.map (u • ·)) := by
    obtain ⟨⟨_, a, rfl⟩, q⟩ := QuotientGroup.mk_out_eq_mul j.range u
    rw [← mv k a (s.map _), List.map_map]
    simp only [t, q, map_mul, mul_smul, smul_comm u (j a)]; rfl
  choose F hF using fun c k => lift (Q.X k) (fun c' s => if c' = c then w • ∑ x, t k s x else 0) (by simp [t, nil]) fun u c' s => by
    split_ifs
    swap; exact smul_zero _
    rw [smul_comm, Finset.smul_sum]
    refine congrArg _ (Fintype.sum_equiv (.mulRight (u : U ⧸ j.range)) _ _ (QuotientGroup.forall_mk.2 fun x => Eq.trans ?_ (T k s (x * u)).symm))
    simp [T, Function.comp_def, smul_smul, mul_comm]
  let r (c) : h.cx ⟶ Q := mkHom (fun k => F c k ∘ₗ h.val k) fun k x => by
    refine Eq.trans ?_ (congrArg (F c _) (val_dif h rfl x).symm)
    refine ind (LinearMap.eqLocus (dif Q k _ ∘ₗ F c k) (F c (k + 1) ∘ₗ h.dLin)) (fun c' s => ?_) (h.val k x)
    change dif Q k _ (F c k _) = F c _ (d _)
    by_cases q : c' = c <;> simp only [(g _).cl, map_cob, hF, q, if_true, if_false, map_zero, ArtinSoluble.Z.K.cob_zero, t, map_smul, map_sum, cl, cob_smul, cob_sum, cob_map]
  have one : ∑ c, r c ≫ φ c = 𝟙 _ := by
    ext k x
    have := ind (LinearMap.eqLocus (∑ c, ((φ c).f k).hom ∘ₗ F c k) (pr h k)) (fun c s => by
      have K (x) : ((φ c).f k).hom (t k s x) = pr h k (θ c s) := by rw [← (g c).move x.out s]; simp [t, hφ]
      rw [LinearMap.mem_eqLocus, LinearMap.sum_apply, Fintype.sum_eq_single c fun c' n => by simp [hF, n.symm]]
      simp only [LinearMap.comp_apply, hF, if_true, map_smul, map_sum, K]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul R, smul_smul, ← Subgroup.index, hw, one_smul]) (h.val k x)
    rw [LinearMap.mem_eqLocus, LinearMap.sum_apply, proj_val_eq_self] at this
    exact (sum_at _ k x).trans this
  refine ⟨C, inferInstance, (r · ≫ π), (ι ≫ φ ·), fun k => ?_⟩
  rw [← one, ← Finset.sum_sub_distrib]
  exact sum_mem fun c _ => by simpa using comp_mem_null_of_right (comp_mem_null_of_left (null_mat.1 z k) (φ c)) (r c)

end ArtinAllFields.Pat.RankOne₂
