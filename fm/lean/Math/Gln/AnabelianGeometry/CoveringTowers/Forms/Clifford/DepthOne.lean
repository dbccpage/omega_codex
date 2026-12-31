import Gln.AnabelianGeometry.CoveringTowers.Algebra.Charpoly
import Gln.AnabelianGeometry.CoveringTowers.Forms.Clifford.Components

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Clifford

open Matrix Forms

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g 1 G} {N : Subgroup X.group} {V : Family p X.group} (Θ : ArtinSystem p X) {i : Θ.index}
  {χ : X.kernel →* PadicAlgCl p} {a e : X.group}

omit [Fact p.Prime] in
theorem kernel_mul_comm (x y : X.kernel) : x * y = y * x :=
  Subtype.ext (derived_one_eq_bot_iff.1 X.derived_kernel_eq_bot _ x.2 _ y.2)

theorem dim_eq_one (i : Θ.index) : (Θ.type i).dim = 1 := (Θ.isIrreducibleRep i).eq_one kernel_mul_comm

theorem eq_trace_smul_one {K : Type} [Field K] {n : ℕ} (hn : n = 1) (A : Matrix (Fin n) (Fin n) K) :
    A = A.trace • 1 := by
  subst hn
  simp [← Matrix.ext_iff, trace_fin_one]

theorem extendRep_eq_smul (i : Θ.index) (e : X.group) :
    extendRep (Θ.type i).rep e = (Θ.type i).character e • 1 :=
  (Θ.type i).character_eq_trace e ▸ eq_trace_smul_one (dim_eq_one Θ i) _

theorem exists_kernelCharacter (i : Θ.index) : ∃ χ : X.kernel →* PadicAlgCl p,
    IsOpen (χ.ker : Set X.kernel) ∧ ∀ x, χ x = (Θ.type i).character (1⁻¹ * x * 1) :=
  ⟨detMonoidHom.comp (Θ.type i).kernelRep,
    ((Θ.type i).isLocallyConstant_kernelRep.comp det).isOpen_fiber 1,
    fun x => by
      rw [MonoidHom.comp_apply, ArtinType.kernelRep_apply, extendRep_eq_smul]
      simp [dim_eq_one]⟩

theorem exists_type_of_character {s : G →ₜ* X.group} (hs : ∀ γ, X.proj (s γ) = γ)
    (hχ : IsOpen (χ.ker : Set X.kernel)) :
    ∃ i δ, ∀ x, χ x = (Θ.type i).character ((s δ)⁻¹ * x * s δ) := by
  let r := (scalar (Fin 1)).toMonoidHom.comp χ
  obtain ⟨i, ⟨h, hh⟩, -⟩ := Θ.existsUnique_conj (r := r) ⟨one_pos,
    (isLocallyConstant_of_isOpen_ker hχ).comp (scalar (Fin 1)), top_unique fun A _ => by
      rw [eq_trace_smul_one rfl A]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, r.map_one⟩)⟩
  refine ⟨i, X.proj h, fun x => ?_⟩
  rw [← (Θ.type i).character_conj (h := (s (X.proj h))⁻¹ * h) (by simp [hs])]
  simpa [r, mul_assoc] using hh x

section

variable (hχ : ∀ x, χ x = (Θ.type i).character (a⁻¹ * x * a))

include hχ

theorem isTrivialOn_of_eq_one [N.Normal] (hN : N ≤ X.kernel) (h : ∀ x : X.kernel, x.1 ∈ N → χ x = 1) :
    (Θ.type i).IsTrivialOn N := by
  have := NeZero.of_pos (Θ.dim_pos i)
  exact Θ.isTrivialOn_of_mul hN a one_ne_zero fun n hn => by
    rw [extendRep_eq_smul, ← hχ ⟨n, hN hn⟩, h _ hn, one_smul, one_mul]

theorem eq_one_iff_isTrivialOn : χ = 1 ↔ (Θ.type i).IsTrivialOn X.kernel :=
  ⟨fun h => isTrivialOn_of_eq_one Θ hχ le_rfl fun _ _ => h ▸ rfl, fun h => MonoidHom.ext fun x => by
    simp [hχ, character_eq_dim h le_rfl (Subgroup.Normal.conj_mem' inferInstance _ x.2 a), dim_eq_one]⟩

theorem contains_of_eq : (Θ.type i).Contains χ := by
  have := NeZero.of_pos (Θ.dim_pos i)
  exact ⟨a, 1, one_ne_zero, fun x =>
    ⟨(Θ.type i).kernel_le_domain (Subgroup.Normal.conj_mem' inferInstance _ x.2 a), by
      rw [← extendRep_of_mem, extendRep_eq_smul, hχ, smul_mulVec, one_mulVec]⟩⟩

theorem mem_characterStabilizer_iff_mem_domain :
    e ∈ characterStabilizer χ ↔ a⁻¹ * e * a ∈ (Θ.type i).domain := by
  rw [← inv_mem_iff, mem_characterStabilizer_iff]
  refine ⟨fun ⟨_, h⟩ => Θ.stabilizer i _ fun x hx => ?_,
    fun h => ⟨Subgroup.normalizer_eq_top X.kernel ▸ trivial, fun x => ?_⟩⟩
  · simpa [hχ, mul_assoc] using h (MulAut.conjNormal a ⟨x, hx⟩)
  · simpa [hχ, mul_assoc] using (Θ.type i).character_conj h (a⁻¹ * x * a)

theorem member_eq_inflation {R} (hV : Agree X V (inducedFamily Θ R)) (ho : IsOpen (χ.ker : Set X.kernel))
    {S : Subgroup X.group} (hS : (Θ.type i).IsTrivialOn S) (heS : a⁻¹ * e * a ∈ S)
    (he : a⁻¹ * e * a ∈ (Θ.type i).domain) : V.member χ e = inflation (R i) (a⁻¹ * e * a) := by
  have hN := (IsOpenIn.map_subtype ho).normalCore
  have hker (x : X.kernel) (hx : x.1 ∈ (χ.ker.map X.kernel.subtype).normalCore) : χ x = 1 :=
    (Subgroup.mem_map_iff_mem X.kernel.subtype_injective).1 (Subgroup.normalCore_le _ hx)
  have hf := isClassFunction_inducedFamily Θ R hN
  rw [Family.member, hV _ hN, hf.eigenspaceTrace_eq hN hker, ← mean_comp_mulEquiv _ (MulAut.conjNormal a),
    ← coefficient_inducedFamily Θ R hN (isTrivialOn_of_eq_one Θ hχ hN.le hker) he]
  refine mean_congr fun x => ?_
  rw [ArtinType.character_mul_inv, hS.extendRep_eq (inv_mem heS) (inv_mem he), hχ, ← hf.conj a trivial,
    ArtinType.character_eq_trace, ArtinType.kernelRep_apply]
  simp [mul_assoc]

end

theorem isUnimodular_of_hasDeterminants {R} (hΘ : Θ.IsSplit) (hR : HasDeterminants ρ Θ R)
    (hV : Agree X V (inducedFamily Θ R)) : IsUnimodular ρ X V := by
  obtain ⟨s, hs, hΘ⟩ := hΘ
  refine ⟨s, hs, fun χ ho h1 => ?_⟩
  obtain ⟨i, δ, hχ⟩ := exists_type_of_character Θ hs ho
  have hd (γ : (characterStabilizer χ).comap s.toMonoidHom) : (s δ)⁻¹ * s γ * s δ ∈ (Θ.type i).domain :=
    (mem_characterStabilizer_iff_mem_domain Θ hχ).1 γ.2
  refine ⟨_, (R i).rep.comp ⟨.mk' (fun γ => ⟨X.proj ((s δ)⁻¹ * s γ * s δ), hd γ⟩)
    fun _ _ => Subtype.ext (by simp [mul_assoc, -ContinuousMonoidHom.coe_toMonoidHom]),
    Continuous.subtype_mk (by fun_prop) _⟩, fun γ => ⟨?_, ?_⟩⟩
  · exact ((member_eq_inflation Θ hχ hV ho (hΘ i) ⟨δ⁻¹ * γ * δ, by simp⟩ (hd γ)).trans
      (inflation_of_mem _ (hd γ))).symm
  · have : ρ.multiplier (X.proj ((s δ)⁻¹ * s γ * s δ)) = ρ.multiplier γ := by
      rw [← map_inv, ← map_mul, ← map_mul, hs, map_mul, mul_comm, ← map_mul, mul_inv_cancel_left]
    rw [← this]
    exact hR i (mt (eq_one_iff_isTrivialOn Θ hχ).2 h1) ⟨_, hd γ⟩

theorem exists_hasDeterminants (hg : 1 ≤ g) (hV : IsIntegralFamily ρ X V) (h : IsUnimodular ρ X V) :
    ∃ (Θ : ArtinSystem p X) (R : _), Θ.IsSplit ∧ HasDimensions Θ R ∧ HasDeterminants ρ Θ R ∧
      Agree X V (inducedFamily Θ R) := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨Θ, hΘ⟩ := exists_system (p := p) _ fun _ _ hr =>
    exists_extends_of_splitting hs hr (hr.eq_one kernel_mul_comm)
  obtain ⟨R, hR, hV⟩ := exists_components hV hg Θ
  refine ⟨Θ, R, ⟨s, hs, hΘ⟩, hR, fun i hi γ => ?_, hV⟩
  obtain ⟨χ, ho, hχ⟩ := exists_kernelCharacter Θ i
  obtain ⟨n, r, hr⟩ := h χ ho (mt (eq_one_iff_isTrivialOn Θ hχ).1 hi)
  have hd (γ : (Θ.type i).base.toSubgroup) : 1⁻¹ * s γ * 1 ∈ (Θ.type i).domain := by simp [hs]
  let γ' : (characterStabilizer χ).comap s.toMonoidHom :=
    ⟨γ, (mem_characterStabilizer_iff_mem_domain Θ hχ).2 (hd γ)⟩
  have ht (j : ℕ) : (r γ' ^ j).trace = ((R i).rep γ ^ j).trace := by
    rw [← map_pow, ← map_pow, (hr _).1]
    refine (member_eq_inflation Θ hχ hV ho (hΘ i) ⟨γ ^ j, by simp⟩ (hd (γ ^ j))).trans ?_
    rw [inflation_of_mem _ (hd _)]
    simp only [inv_one, one_mul, mul_one, hs]
  obtain rfl : n = (R i).dim := by simpa using ht 0
  rw [← (hr γ').2, det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff, Charpoly.eq_of_trace_pow_eq ht]

end MainClauses.AnabelianReciprocity.Tower.Clifford
