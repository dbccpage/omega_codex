import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.Shift

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity
open Matrix Chevalley Cartan
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [CommRing R] [CommRing S]
  (z : Rˣ) (a b μ : ι → ℤ) (α : C.Root)

variable (C) in
def coef (j : ι) : ℤ := (μ ᵥ* C.A.adjugate) j / C.A.det

theorem coef_add (c) : coef C (μ + c ᵥ* C.A) = coef C μ + c := funext fun j => by
  simp only [coef, add_vecMul, vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Int.add_mul_ediv_left _ _ ((C.A_reg_pos j).trans_eq (C.A_reg j)).ne'

theorem coef_vecMul (c) : coef C (c ᵥ* C.A) = c := by
  rw [← zero_add (c ᵥ* _), coef_add]; ext; simp [coef]

theorem coef_root : coef C α.wt ᵥ* C.A = α.wt := by obtain ⟨c, e, -⟩ := α.exists_coeff; rw [e, coef_vecMul]

def value : ℤ := coef C α.wt ⬝ᵥ a

@[simp] theorem value_simple (i) : value a (C.simple i) = a i := by
  rw [value, show (C.simple i).wt = Pi.single i 1 ᵥ* C.A from (single_one_vecMul i C.A).symm, coef_vecMul]; simp

@[simp] theorem value_neg : value a (-α) = -value a α := by
  rw [value, value, Root.neg_wt, ← neg_dotProduct, ← coef_vecMul (C := C) (-coef C α.wt), neg_vecMul, coef_root]

@[simp] theorem neg_value : value (-a) α = -value a α := dotProduct_neg _ _
@[simp] theorem value_mulVec : value (C.A *ᵥ μ) α = α.wt ⬝ᵥ μ := by rw [value, dotProduct_mulVec, coef_root]

variable {a α} in
theorem value_nonneg (h : 0 ≤ a) (p : α.Pos) : 0 ≤ value a α := by
  obtain ⟨c, q, e⟩ := p.mem_cone
  rw [value, e, coef_vecMul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (q i) (h i)

variable {a α} in
theorem value_nonpos (h : 0 ≤ a) (p : ¬α.Pos) : value a α ≤ 0 := by simpa using value_nonneg h (Root.neg_pos.2 p)

variable {G} in
theorem mem_of_roots (H : Subgroup (G.points R)) (h : ∀ α c, root G α c ∈ H) (x) : x ∈ H :=
  (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).1 (G.points_le (H := H.map (Subgroup.subtype _)) (fun _ c => ⟨⟨_, h _ c, rfl⟩, _, h _ c, rfl⟩) x.2)

variable {G} in
theorem eq_of_roots {M : Type} [Group M] (f g : G.points R →* M) (h : ∀ α c, f (root G α c) = g (root G α c)) (x) : f x = g x :=
  mem_of_roots (f.eqLocus g) h x

def coweight : GL n R := diagGL fun k => z ^ (coef C (G.wt k) ⬝ᵥ a)

theorem coweight_conj (c) : MulAut.conj (coweight G z a) (G.x α c) = G.x α ((z ^ value a α).1 * c) := by
  refine mul_inv_eq_of_eq_mul (Units.ext ?_)
  simp only [Units.val_mul, coe_x, coweight, coe_diagGL]
  refine diagonal_mul_exp (fun k l ne => ?_) c
  rw [eq_add_of_sub_eq' ((G.wt_E α k l ne).trans (coef_root α).symm), coef_add, add_dotProduct, _root_.zpow_add, mul_comm, value]

def outer : G.points R →* G.points R := ((MulAut.conj (coweight G z a)).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ <|
  mem_of_roots ((G.points R).comap _) fun α c => Set.mem_of_eq_of_mem (s := (G.points R : Set (GL n R))) (coweight_conj G z a α c) (G.x_mem _ _)

theorem outer_root (c) : outer G z a (root G α c) = root G α ((z ^ value a α).1 * c) := Subtype.ext (coweight_conj ..)
theorem outer_toral (y) : outer G z a (toral G y) = toral G y := Subtype.ext ((Commute.all _ _).map diagGL).mul_inv_cancel

theorem outer_add (x) : outer G z (a + b) x = outer G z a (outer G z b x) :=
  eq_of_roots _ ((outer G z a).comp (outer G z b)) (by simp [outer_root, value, _root_.zpow_add, mul_assoc]) x

@[simp] theorem outer_zero (x) : outer G z 0 x = x := eq_of_roots _ (.id _) (by simp [outer_root, value]) x

theorem outer_mulVec (x) : outer G z (C.A *ᵥ μ) x = toral G (z ^ μ ·) * x * (toral G (z ^ μ ·))⁻¹ :=
  eq_of_roots _ (MulAut.conj _).toMonoidHom (by simp [outer_root, toral_conj]) x

theorem map_root (f : R →+* S) (c) : G.mapPoints f (root G α c) = root G α (f c) := Subtype.ext (G.map_x ..)

theorem map_outer (f : R →+* S) (x) : G.mapPoints f (outer G z a x) = outer G (Units.map f z) a (G.mapPoints f x) :=
  eq_of_roots ((G.mapPoints f).comp _) ((outer G _ a).comp (G.mapPoints f)) (by simp [outer_root, map_root, ← map_zpow]) x

theorem continuous_outer [TopologicalSpace R] [IsTopologicalRing R] : Continuous (outer G z a) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

def outerAut : Multiplicative (ι → ℤ) →* MulAut (G.points R) := .mk'
  (fun a => ⟨⟨outer G z a.toAdd, outer G z (-a.toAdd), fun _ => by simp [← outer_add], fun _ => by simp [← outer_add]⟩, map_mul (outer G z a.toAdd)⟩)
  fun _ _ => MulEquiv.ext (outer_add G z _ _)

structure Extension where
  Γ : Type
  [group : Group Γ]
  inc : G.points R →* Γ
  t : (ι → ℤ) → Γ
  injective : Function.Injective inc
  add (c d) : t (c + d) = t c * t d
  conj (c x) : t c * inc x = inc (outer G z c x) * t c
  inner (ν) : t (C.A *ᵥ ν) = inc (toral G (z ^ ν ·))
  cover (g) : ∃ x a, g = inc x * t a
  of_mem (c) : t c ∈ inc.range → ∃ μ, C.A *ᵥ μ = c

attribute [instance] Extension.group

instance : Nonempty (Extension G z) := by
  let f : Multiplicative (ι → ℤ) →* G.points R ⋊[outerAut G z] _ := .mk' (fun μ => ⟨(toral G (z ^ μ.toAdd ·))⁻¹, .ofAdd (C.A *ᵥ μ.toAdd)⟩) fun μ ν =>
    SemidirectProduct.ext (by
      change _ = _ * outer G z _ _
      simp only [← map_inv, outer_toral, ← map_mul]
      exact congrArg _ (funext fun i => by simp [_root_.zpow_add, mul_comm])) (mulVec_add ..)
  have out (a x) : outerAut G z a x = outer G z a.toAdd x := rfl
  have : f.range.Normal := ⟨by
    rintro _ ⟨μ, rfl⟩ g
    exact ⟨μ, eq_mul_inv_of_mul_eq (SemidirectProduct.ext (by simp [f, out, outer_toral, outer_mulVec, mul_assoc]) (mul_comm _ _))⟩⟩
  refine ⟨{ Γ := _ ⧸ f.range, inc := (QuotientGroup.mk' _).comp SemidirectProduct.inl, t a := QuotientGroup.mk' _ (.inr (.ofAdd a))
            injective := (injective_iff_map_eq_one _).2 fun x e => ?_, add := by simp, conj a x := ?_, inner μ := ?_, cover := ?_, of_mem a := ?_ }⟩
  · obtain ⟨μ, e⟩ := (QuotientGroup.eq_one_iff _).1 e
    obtain rfl : μ = 1 := C.dual.vecMul_injective ((vecMul_transpose C.A μ.toAdd).trans ((show C.A *ᵥ μ.toAdd = 0 from congr(($e).right)).trans (zero_vecMul C.dual.A).symm))
    simpa using congr(($e).left).symm
  · exact congrArg (QuotientGroup.mk' f.range) (SemidirectProduct.ext (by simp [out]) (by simp))
  · exact ((QuotientGroup.eq (s := f.range)).2 ⟨.ofAdd μ, SemidirectProduct.ext (by simp [f]) (by simp [f])⟩).symm
  · rintro ⟨g⟩; exact ⟨g.left, g.right, congrArg (QuotientGroup.mk' f.range) g.inl_left_mul_inr_right.symm⟩
  · exact fun ⟨x, e⟩ => (QuotientGroup.eq.1 e).imp fun μ e => by simpa [f] using! congr(($e).right)

end ArthurParameters.Change.KatoIdentity
