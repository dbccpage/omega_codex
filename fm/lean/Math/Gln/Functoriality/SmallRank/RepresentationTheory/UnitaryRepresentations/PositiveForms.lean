import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.SmallRank.PadicGroups.GenericIrreducibility.DensityAndComplements
open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer
section alg
variable {A B Y : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup Y] [Module ℂ Y]
  {ip ipA : A →ₗ⋆[ℂ] A →ₗ[ℂ] ℂ} {ipB : B →ₗ⋆[ℂ] B →ₗ[ℂ] ℂ} {ipY : Y →ₗ⋆[ℂ] Y →ₗ[ℂ] ℂ}
theorem PD.zero (h : PD ip) {x} (e : ip x x = 0) : x = 0 := by
  by_contra z
  have := h.1 x z
  rw [e] at this; simp at this
theorem PD.ext (h : PD ip) {x y} (e : ∀ z, ip z x = ip z y) : x = y :=
  sub_eq_zero.1 (h.zero (by rw [map_sub (ip (x - y)), e, sub_self]))
theorem PD.frame (h : PD ip) (W : Submodule ℂ A) [FiniteDimensional ℂ W] : ∃ (m : ℕ) (e : Fin m → A), IsOrthonormalForForm ip e ∧
    (∀ a, e a ∈ W) ∧ ∀ x ∈ W, ∑ a, ip (e a) x • e a = x := by
  let c : InnerProductSpace.Core ℂ W :=
    { inner := fun x y => ip x.1 y.1
      conj_inner_symm := fun x y => (h.2 _ _).symm
      re_inner_nonneg := fun x => by
        by_cases z : x.1 = 0
        · simp [z]
        · exact (h.1 _ z).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x e => Subtype.ext (h.zero e) }
  let := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ W := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℂ W
  refine ⟨_, fun a => (b a).1, fun a a' => orthonormal_iff_ite.1 b.orthonormal a a', fun a => (b a).2, fun x hx => ?_⟩
  have := congrArg Subtype.val (b.sum_repr' ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at this
  exact this
theorem fd_map₂ (b : A →ₗ[ℂ] B →ₗ[ℂ] Y) (h : Submodule.map₂ b ⊤ ⊤ = ⊤) (S : Finset Y) :
    ∃ W : Submodule ℂ A, FiniteDimensional ℂ W ∧ ∀ y ∈ S, y ∈ Submodule.map₂ b W ⊤ := by
  classical
  have k : ∀ y, ∃ W : Submodule ℂ A, FiniteDimensional ℂ W ∧ y ∈ Submodule.map₂ b W ⊤ := fun y => by
    have hy : y ∈ Submodule.map₂ b ⊤ ⊤ := h ▸ trivial
    rw [Submodule.map₂_eq_span_image2] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, -, x, -, rfl⟩ := hy
      exact ⟨ℂ ∙ a, inferInstance, Submodule.apply_mem_map₂ _ (Submodule.mem_span_singleton_self a) trivial⟩
    | zero => exact ⟨⊥, inferInstance, zero_mem _⟩
    | add _ _ _ _ h1 h2 =>
      obtain ⟨W, _, h1⟩ := h1
      obtain ⟨W', _, h2⟩ := h2
      exact ⟨W ⊔ W', inferInstance, add_mem (Submodule.map₂_le_map₂_left le_sup_left h1)
        (Submodule.map₂_le_map₂_left le_sup_right h2)⟩
    | smul c _ _ h1 => exact h1.imp fun W h => ⟨h.1, Submodule.smul_mem _ _ h.2⟩
  choose W fd hW using k
  exact ⟨S.sup W, inferInstance, fun y hy => Submodule.map₂_le_map₂_left (Finset.le_sup hy) (hW y)⟩
structure IsTensorProductForm (b : A →ₗ[ℂ] B →ₗ[ℂ] Y) (ipA : A →ₗ⋆[ℂ] A →ₗ[ℂ] ℂ) (ipB : B →ₗ⋆[ℂ] B →ₗ[ℂ] ℂ)
    (ipY : Y →ₗ⋆[ℂ] Y →ₗ[ℂ] ℂ) : Prop where
  pA : PD ipA
  pB : PD ipB
  eq : ∀ a a' x x', ipY (b a x) (b a' x') = ipA a a' * ipB x x'
  span : Submodule.map₂ b ⊤ ⊤ = ⊤
variable {b : A →ₗ[ℂ] B →ₗ[ℂ] Y}
theorem IsTensorProductForm.flip (h : IsTensorProductForm b ipA ipB ipY) : IsTensorProductForm b.flip ipB ipA ipY :=
  ⟨h.pB, h.pA, fun _ _ _ _ => (h.eq _ _ _ _).trans (mul_comm _ _), by rw [Submodule.map₂_flip, h.span]⟩
theorem IsTensorProductForm.contr (h : IsTensorProductForm b ipA ipB ipY) (a : A) : ∃ q : Y →ₗ[ℂ] B, ∀ u y, ipB u (q y) = ipY (b a u) y := by
  let P : Submodule ℂ Y :=
    { carrier := {y | ∃ z, ∀ u, ipB u z = ipY (b a u) y}
      zero_mem' := ⟨0, fun u => by simp⟩
      add_mem' := fun ⟨z, h⟩ ⟨z', h'⟩ => ⟨z + z', fun u => by simp [h, h']⟩
      smul_mem' := fun c _ ⟨z, h⟩ => ⟨c • z, fun u => by simp [h]⟩ }
  have : ⊤ ≤ P := h.span ▸ Submodule.map₂_le.2 fun a' _ x _ => ⟨ipA a a' • x, fun u => by simp [h.eq]⟩
  choose q hq using fun y => this (Submodule.mem_top (x := y))
  exact ⟨⟨⟨q, fun x y => h.pB.ext fun z => by simp [hq]⟩, fun c x => h.pB.ext fun z => by simp [hq]⟩, fun u y => hq y u⟩
theorem IsTensorProductForm.q_eq (h : IsTensorProductForm b ipA ipB ipY) {a} {q : Y →ₗ[ℂ] B} (hq : ∀ u y, ipB u (q y) = ipY (b a u) y) (a' x) :
    q (b a' x) = ipA a a' • x := h.pB.ext fun z => by simp [hq, h.eq]
theorem IsTensorProductForm.key (h : IsTensorProductForm b ipA ipB ipY) (W : Submodule ℂ A) [FiniteDimensional ℂ W] :
    ∃ (m : ℕ) (e : Fin m → A) (q : Fin m → Y →ₗ[ℂ] B), IsOrthonormalForForm ipA e ∧ (∀ a, e a ∈ W) ∧
    (∀ a u y, ipB u (q a y) = ipY (b (e a) u) y) ∧ ∀ (Z : Type) [AddCommGroup Z] [Module ℂ Z]
      (c : A →ₗ[ℂ] B →ₗ[ℂ] Z) (φ : Z →ₗ[ℂ] Y), (∀ a x, φ (c a x) = b a x) →
      ∀ t ∈ Submodule.map₂ c W ⊤, ∑ a, c (e a) (q a (φ t)) = t := by
  obtain ⟨m, e, on, eW, he⟩ := h.pA.frame W
  choose q hq using fun a => h.contr (e a)
  refine ⟨m, e, q, on, eW, hq, fun Z _ _ c φ hφ t ht => ?_⟩
  have : Submodule.map₂ c W ⊤ ≤ LinearMap.eqLocus (∑ a, c (e a) ∘ₗ q a ∘ₗ φ) LinearMap.id :=
    Submodule.map₂_le.2 fun w hw x _ => by
      simp only [LinearMap.mem_eqLocus, LinearMap.sum_apply, LinearMap.comp_apply, hφ, h.q_eq (hq _), LinearMap.id_apply]
      conv_rhs => rw [← he w hw]
      simp
  simpa using this ht
theorem IsTensorProductForm.bij (h : IsTensorProductForm b ipA ipB ipY) : Function.Bijective (TensorProduct.lift b) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun t e => ?_, LinearMap.range_eq_top.1 (eq_top_iff.2
    (h.span ▸ Submodule.map₂_le.2 fun a _ x _ => ⟨a ⊗ₜ x, rfl⟩))⟩
  obtain ⟨W, _, hW⟩ := fd_map₂ _ (TensorProduct.map₂_mk_top_top_eq_top ℂ A B) {t}
  obtain ⟨m, e', q, -, -, -, k⟩ := h.key W
  rw [← k _ _ (TensorProduct.lift b) (fun _ _ => rfl) t (hW t (by simp))]; simp [e]
end alg
section rep
variable {G V V' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ G V} {π' : Representation ℂ G V'} {ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
theorem rep_apply_rep_inv_apply (g x) : π g (π g⁻¹ x) = x := by rw [← LB.pi_mul]; simp
theorem inj_of (h : ∀ W : Submodule ℂ V, (∀ h, ∀ ξ ∈ W, π h ξ ∈ W) → W = ⊥ ∨ W = ⊤) {φ : V →ₗ[ℂ] V'} (h0 : φ ≠ 0)
    {ρ : G → V' →ₗ[ℂ] V'} (e : ∀ g x, φ (π g x) = ρ g (φ x)) : Function.Injective φ :=
  LinearMap.ker_eq_bot.1 ((h _ fun g x hx => by
    rw [LinearMap.mem_ker] at hx ⊢; rw [e, hx, map_zero]).resolve_right fun t => h0 (LinearMap.ker_eq_top.1 t))
variable [TopologicalSpace G]
theorem iso_of_irreducible_of_ne_zero₂ (h : Irred π) (h' : Irred π') {φ : V →ₗ[ℂ] V'} (h0 : φ ≠ 0) (e : ∀ g x, φ (π g x) = π' g (φ x)) :
    AreIsomorphicRepresentations π π' := ⟨.ofBijective φ ⟨inj_of h.2 h0 e, LinearMap.range_eq_top.1 ((h'.2 _ (by
      rintro g _ ⟨x, rfl⟩; exact ⟨_, e g x⟩)).resolve_left fun t => h0 (LinearMap.range_eq_bot.1 t))⟩, e⟩
def stab (π : Representation ℂ G V) (x : V) : Subgroup G :=
  (MulAction.stabilizer (Module.End ℂ V)ˣ x).comap π.asGroupHom
theorem schur_adm (ha : Admis π) (hi : Irred π) (T : Module.End ℂ V) (hT : ∀ h x, T (π h x) = π h (T x)) :
    ∃ c : ℂ, ∀ x, T x = c • x := by
  have := hi.1
  obtain ⟨x₁, hx₁⟩ := exists_ne (0 : V)
  have := LB.fd_adm ha (J := stab π x₁) (ha.1 x₁)
  have : Nontrivial (LB.fx π (stab π x₁)) := ⟨⟨x₁, fun _ h => h⟩, 0, fun h => hx₁ (congrArg Subtype.val h)⟩
  have hm : ∀ x ∈ LB.fx π (stab π x₁), T x ∈ LB.fx π (stab π x₁) := fun x hx j hj => by rw [← hT, hx j hj]
  obtain ⟨χ, hχ⟩ := Module.End.exists_eigenvalue (T.restrict hm)
  obtain ⟨⟨x₀, _⟩, hx⟩ := hχ.exists_hasEigenvector
  have e : T x₀ = χ • x₀ := congrArg Subtype.val hx.apply_eq_smul
  have h0 : x₀ ≠ 0 := fun h => hx.2 (Subtype.ext h)
  refine ⟨χ, fun x => ?_⟩
  have := (hi.2 (Module.End.eigenspace T χ) fun h ξ hξ => by
    rw [Module.End.mem_eigenspace_iff] at hξ ⊢
    rw [hT, hξ, map_smul]).resolve_left fun h =>
      h0 ((Submodule.eq_bot_iff _).1 h x₀ (Module.End.mem_eigenspace_iff.2 e))
  exact Module.End.mem_eigenspace_iff.1 (this ▸ Submodule.mem_top)
variable [IsTopologicalGroup G]
theorem smooth_iff : Smooth π ↔ ∀ x, ∀ᶠ h in 𝓝 (1 : G), π h x = x :=
  ⟨fun h x => (h x).mem_nhds (by simp), fun h x => (stab π x).isOpen_of_mem_nhds (h x)⟩
theorem HasCompactOpenSubgroupBasis.fix (lg : HasCompactOpenSubgroupBasis G) (hs : Smooth π) (x : V) :
    ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ x ∈ LB.fx π J :=
  (lg _ (smooth_iff.1 hs x)).imp fun J h => ⟨h.1, h.2.1, fun _ hk => h.2.2 hk⟩
theorem exists_fixed_average_mem_invariant (hs : Smooth π) {J : Subgroup G} (hJ : IsCompact (J : Set G)) {W : Submodule ℂ V}
    (hW : ∀ h, ∀ ξ ∈ W, π h ξ ∈ W) {w} (hw : w ∈ W) : ∃ e ∈ W ⊓ LB.fx π J,
    ∀ φ : V →ₗ[ℂ] ℂ, (∀ k ∈ J, ∀ x, φ (π k x) = φ x) → φ e = φ w := by
  let ρ : Representation ℂ G W :=
    { toFun := fun k => (π k).restrict (hW _)
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have hρ : Smooth ρ := fun x => by
    convert hs x.1 using 2; ext k; exact Subtype.ext_iff
  obtain ⟨e, he, he'⟩ := LB.mean hρ hJ ⟨w, hw⟩ fun j hj => ⟨j, hj, rfl⟩
  refine ⟨e, ⟨e.2, fun j hj => congrArg Subtype.val (he j hj)⟩, fun φ hφ => ?_⟩
  have h2 := LB.coinvariantsKer_le₂ (S := LinearMap.ker (φ ∘ₗ W.subtype)) (fun j hj ξ => by
    change φ (π j ξ - ξ) = 0
    rw [map_sub, hφ j hj, sub_self]) he'
  change φ (e - w) = 0 at h2
  rwa [map_sub, sub_eq_zero] at h2
theorem compl (hs : Smooth π) (pd : PD ip) (inv : ∀ g x y, ip (π g x) (π g y) = ip x y) {J : Subgroup G}
    (hJ : IsCompact (J : Set G)) {W : Submodule ℂ V} (hW : ∀ h, ∀ ξ ∈ W, π h ξ ∈ W)
    [FiniteDimensional ℂ (W ⊓ LB.fx π J : Submodule ℂ V)] {x} (hx : x ∈ LB.fx π J) :
    ∃ w ∈ W ⊓ LB.fx π J, ∀ w' ∈ W, ip (x - w) w' = 0 := by
  obtain ⟨m, e, on, eW, he⟩ := pd.frame (W ⊓ LB.fx π J)
  have mem : ∑ a, ip (e a) x • e a ∈ W ⊓ LB.fx π J := Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (eW a)
  refine ⟨_, mem, fun w' hw' => ?_⟩
  obtain ⟨f, hf, k⟩ := exists_fixed_average_mem_invariant hs hJ hW hw'
  rw [← k _ fun j hj y => by rw [← inv j _ y, sub_mem hx mem.2 j hj], ← he f hf, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  have : ip (e a) (x - ∑ a, ip (e a) x • e a) = 0 := by simp [on a]
  rw [map_smul, pd.2 (e a), this]; simp
theorem form_uniq (lg : HasCompactOpenSubgroupBasis G) (ha : Admis π) (hi : Irred π) (pd : PD ip)
    (inv : ∀ g x y, ip (π g x) (π g y) = ip x y) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hB : ∀ g x y, B (π g x) (π g y) = B x y) : ∃ c : ℂ, ∀ x y, B x y = c * ip x y := by
  have k : ∀ x, ∃ z, ∀ y, ip z y = B x y := fun x => by
    obtain ⟨J, Jo, Jc, hx⟩ := lg.fix ha.1 x
    have := LB.fd_adm ha Jo
    obtain ⟨m, e, on, eW, he⟩ := pd.frame (LB.fx π J)
    have mem : ∑ a, starRingEnd ℂ (B x (e a)) • e a ∈ LB.fx π J :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (eW a)
    refine ⟨∑ a, starRingEnd ℂ (B x (e a)) • e a, fun y => ?_⟩
    obtain ⟨f, hf, k⟩ := exists_fixed_average_mem_invariant ha.1 Jc (W := ⊤) (fun _ _ _ => trivial) (Submodule.mem_top (x := y))
    rw [← k _ fun j hj y => by rw [← inv j _ y, mem j hj], ← k _ fun j hj y => by rw [← hB j _ y, hx j hj]]
    conv_rhs => rw [← he f hf.2]
    simp [mul_comm]
  choose T hT using k
  have ext : ∀ {x y}, (∀ z, ip x z = ip y z) → x = y := fun h => pd.ext fun z => by rw [pd.2, h, ← pd.2]
  obtain ⟨c, hc⟩ := schur_adm ha hi ⟨⟨T, fun x y => ext fun z => by simp [hT]⟩, fun c x => ext fun z => by simp [hT]⟩
    fun g x => ext fun z => by
      show ip (T _) _ = ip (π g (T x)) _
      rw [← rep_apply_rep_inv_apply (π := π) g z, hT, hB, inv, hT]
  exact ⟨starRingEnd ℂ c, fun x y => by rw [← hT, show T x = c • x from hc x]; simp⟩
end rep
end LocalHarmonicAnalysis
