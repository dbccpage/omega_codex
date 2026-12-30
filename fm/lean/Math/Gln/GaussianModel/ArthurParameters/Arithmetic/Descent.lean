import Gln.GaussianModel.ArthurParameters.Arithmetic.CongruenceSubgroups
import Gln.GaussianModel.ArthurParameters.Arithmetic.HermitianGenerator
import Gln.GaussianModel.ArthurParameters.Arithmetic.InvariantPolynomials

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Arithmetic
open Matrix RamanujanBound.Arith Chevalley Topology
open scoped ComplexOrder Kronecker
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)

section
variable {r : Type} [Fintype r] [DecidableEq r] (f : R →+* Matrix r r S)

def blocks : Matrix n n R →+* Matrix (n × r) (n × r) S := (compRingEquiv n r S).toRingHom.comp f.mapMatrix

theorem blocks_apply (X : Matrix n n R) (a b) : blocks f X a b = f (X a.1 b.1) a.2 b.2 := rfl
theorem blocks_intMap (B : Matrix n n ℤ) : blocks f (intMap R B) = intMap S (B ⊗ₖ 1) := by
  ext; simp [blocks_apply, one_apply, ← diagonal_intCast, diagonal_apply]

variable (r) in
theorem posDef_blocks : (intMap ℂ (G.posForm ⊗ₖ (1 : Matrix r r ℤ))).PosDef := by
  convert (posDef_complex G.posDef_posForm).kronecker (PosDef.one (n := r)); ext; simp [one_apply]
end

namespace Above
variable {p : ℕ} {O F K : Type} [CommRing O] [NontriviallyNormedField F] [Algebra O F] [NormedField K] [NormedAlgebra F K] {E : CMFieldOrder p O F} (T : Above K E)

abbrev L : Matrix n n K →+* Matrix (n × Fin T.r) (n × Fin T.r) F := blocks (Algebra.leftMulMatrix T.b).toRingHom

theorem L_injective : Function.Injective (T.L (n := n)) := (compRingEquiv ..).injective.comp (map_injective (Algebra.leftMulMatrix_injective T.b))
theorem map_blocks (X : Matrix n n T.A) : (blocks T.j X).map E.ι = T.L (X.map T.κ) := by ext; simp [blocks_apply, T.map_κ]
theorem map_blocks' (X : Matrix n n T.A) : (blocks T.j X)ᴴ.map E.ι = T.L (X.map T.κ')ᵀ := by ext; simp [blocks_apply, T.map_κ']

variable (n) in
def Θ : Matrix (n × Fin T.r) (n × Fin T.r) E.Λ := compRingEquiv _ _ _ (diagonal fun _ => T.θ)

theorem exists_Θ : ∃ a, T.Θ n = blocks T.j (scalar n a) := (T.exists_eq (.refl _)).imp fun a e => by simp [Θ, blocks, e]

theorem commute_L (X) : Commute (T.L X) ((T.Θ n).map E.ι) := by
  obtain ⟨a, e⟩ := T.exists_Θ (n := n)
  rw [e, map_blocks]
  exact .map (by simpa using (scalar_commute (T.κ a) (.all _) X).symm) _

theorem exists_blocks {X} (c : Commute X (T.Θ n)) : ∃ Y, blocks T.j Y = X := by
  obtain ⟨X, rfl⟩ := (compRingEquiv ..).surjective X
  choose Y e using fun a b => T.exists_eq (X := X a b) (by simpa [commute_iff_eq] using congr($((c.of_map (compRingEquiv ..).injective).eq) a b))
  exact ⟨of Y, congrArg (compRingEquiv ..) (Matrix.ext e)⟩

theorem isClosedEmbedding_L [CompleteSpace F] : IsClosedEmbedding (T.L (n := n)) :=
  have := Module.Finite.of_basis T.b
  LinearMap.isClosedEmbedding_of_injective (𝕜 := F) (f := ⟨⟨T.L (n := n), map_add _⟩, fun _ _ => by ext; simp [blocks_apply]⟩) (LinearMap.ker_eq_bot.2 T.L_injective)

variable [CharZero K]

def embed : G.points K →* SL[n × Fin T.r, F] := .mk' (fun g => ⟨T.L g.1.1,
  G.hom_eq_one (Rat.castHom K) (detMonoidHom.comp (T.L.toMonoidHom.comp ((Units.coeHom (Matrix n n K)).comp (G.points K).subtype))) g⟩)
    fun _ _ => Subtype.ext (map_mul T.L _ _)

theorem coe_embed (g) : (T.embed G g).1 = T.L g.1.1 := rfl

def Γ : Subgroup SL[n × Fin T.r, E.Λ] := special E.Λ (G.posForm ⊗ₖ 1) ⊓ (T.embed G).range.comap (SpecialLinearGroup.map E.ι)

variable [CharZero F]

theorem commute_of_eq {X Y} (e : T.L Y = E.ι.mapMatrix X) : Commute X (T.Θ n) :=
  .of_map (f := E.ι.mapMatrix) (map_injective (injective_of_algebraic _)) (e ▸ T.commute_L Y)

variable [IsDomain O] [IsDiscreteValuationRing O]

theorem mem_range_of_modulo {η : SL[n × Fin T.r, E.Λ]} (h : ∀ M ≠ 0, ∃ δ ∈ T.Γ G, modulo M η.1 = modulo M δ.1) : η.map E.ι ∈ (T.embed G).range := by
  obtain ⟨X, e⟩ := T.exists_blocks (X := η.1) <| eq_of_modulo E fun M ne => by
    obtain ⟨δ, ⟨-, g, f⟩, e⟩ := h M ne
    simpa only [map_mul, e] using congrArg (modulo M) (T.commute_of_eq (X := δ.1) congr($f.1)).eq
  have f : T.L (X.map T.κ) = (η.map E.ι).1 := by rw [← map_blocks, e]; rfl
  have reg : IsUnit (X.map T.κ) := IsArtinianRing.isUnit_iff_isRightRegular.2 fun Y Z o =>
    T.L_injective ((η.map E.ι).toGL.isUnit.mul_right_cancel (by simpa only [map_mul, f] using! congrArg T.L o))
  refine ⟨⟨reg.unit, G.scheme_eq_points.le (G.mem_scheme.2 fun P m => ?_)⟩, Subtype.ext f⟩
  have zero (X : Matrix n n T.A) : ev (X.map T.κ) P = 0 ↔ T.j (ev X P) = 0 := by
    rw [← map_ev, ← map_eq_zero_iff _ (Algebra.leftMulMatrix_injective T.b), T.map_κ]
    exact map_eq_zero_iff E.ι.mapMatrix (map_injective (injective_of_algebraic _))
  refine (zero X).2 (eq_of_modulo E fun M ne => ?_)
  obtain ⟨δ, ⟨-, g, f⟩, o⟩ := h M ne
  obtain ⟨Y, e'⟩ := T.exists_blocks (T.commute_of_eq (X := δ.1) congr($f.1))
  have : g.1.1 = Y.map T.κ := T.L_injective (by rw [← map_blocks, e']; exact congr($f.1))
  rw [← (zero Y).1 (this ▸ G.mem_scheme.1 (G.points_le_scheme g.2) P m)]
  let φ := (modulo M).comp T.j
  have ker (x y) : Ideal.Quotient.mk (RingHom.ker φ) x = Ideal.Quotient.mk _ y ↔ φ x = φ y := Ideal.Quotient.eq.trans (RingHom.sub_mem_ker_iff φ)
  refine (ker ..).1 ?_
  rw [← e, ← e'] at o
  rw [map_ev, map_ev]
  exact congrArg (ev · P) (Matrix.ext fun a b => (ker ..).2 (Matrix.ext fun i k => congr($o (a, i) (b, k))))

variable [IsLocal p O F] [IsFractionRing O F] [Finite (IsLocalRing.ResidueField O)]

theorem cocompact_centraliser : ∃ γ : G.points K → SL[n × Fin T.r, E.Λ], (∀ g, γ g ∈ special E.Λ (G.posForm ⊗ₖ 1) ∧ Commute (γ g).1 (T.Θ n)) ∧
    Bdd fun g => T.embed G g * (γ g).map E.ι := by
  have pos := posDef_blocks G (Fin T.r)
  obtain ⟨γ, u, b⟩ : ∃ γ : G.points K → SL[n × Fin T.r, E.Λ], (∀ g, γ g ∈ special E.Λ (G.posForm ⊗ₖ 1)) ∧ Bdd fun g => T.embed G g * (γ g).map E.ι :=
    let ⟨γ, u, Z, c, m⟩ := cocompact_unitary E pos; ⟨γ ∘ T.embed G, fun _ => u _, Z, c, fun _ => m _⟩
  have i : Bdd fun g => ((γ g)⁻¹.1 * T.Θ n * (γ g).1).map E.ι := b.map (fun c => c⁻¹.1 * (T.Θ n).map E.ι * c.1)
    (((SpecialLinearGroup.isClosedEmbedding_val.continuous.matrix_adjugate).mul_const _).mul continuous_subtype_val) fun g => by
    simp only [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, ← map_inv, coe_embed, mul_assoc, Matrix.map_mul]
    rw [Commute.left_comm (S := Matrix (n × Fin T.r) (n × Fin T.r) F) (T.commute_L g⁻¹.1.1), ← mul_assoc (T.L _), ← map_mul, Subgroup.coe_inv, Units.inv_mul, map_one, one_mul]; rfl
  have self : (T.Θ n)ᴴ * intMap E.Λ (G.posForm ⊗ₖ 1) = intMap E.Λ (G.posForm ⊗ₖ 1) * T.Θ n := by
    obtain ⟨a, e⟩ := T.exists_Θ (n := n)
    rw [show (T.Θ n)ᴴ = T.Θ n by ext a b; by_cases o : a.1 = b.1 <;> simp [Θ, diagonal_apply, o, eq_comm (a := b.1), IsHermitian.apply T.hermitian],
      e, ← blocks_intMap T.j]
    exact (scalar_commute a (.all _) _).map _
  obtain ⟨r, e, b⟩ := b.descend <| finite_of_adjoint E pos (fun g => by
    have := (SemiconjBy.mul_right (adjoint_special (u g)).symm self.symm).mul_right (adjoint_special (inv_mem (u g))).symm
    simpa only [conjTranspose_mul, inv_inv, mul_assoc] using this.eq.symm) i i fun s =>
      ((bdd_unitary E pos (fun g => inv_mem (u g)) s).prod (bdd_unitary E pos u s)).map (fun x => x.1 * (T.Θ n).map (E.σ s) * x.2) (by fun_prop)
        fun g => by simp only [Matrix.map_mul]; rfl
  refine ⟨_, fun g => ⟨mul_mem (u g) (inv_mem (u (r g))), ?_⟩, b⟩
  have : (γ (r g)).toGL⁻¹.1 * T.Θ n * (γ (r g)).toGL = (γ g).toGL⁻¹.1 * T.Θ n * (γ g).toGL := e g
  change (γ g).toGL.1 * (γ (r g)).toGL⁻¹.1 * _ = _ * ((γ g).toGL.1 * (γ (r g)).toGL⁻¹.1)
  simpa only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] using congr((γ g).toGL.1 * $this * (γ (r g)).toGL⁻¹.1)

variable [CompleteSpace F]

theorem cocompact : ∃ γ : G.points K → _, (∀ g, γ g ∈ T.Γ G) ∧ Bdd fun g => T.embed G g * (γ g).map E.ι := by
  obtain ⟨γ, u, b⟩ := T.cocompact_centraliser G
  obtain ⟨s, inv, sep⟩ := exists_invariants G
  obtain ⟨B, hB⟩ := isUnit_form (posDef_complex G.posDef_posForm) K
  choose X e using fun g => T.exists_blocks (u g).2
  choose h m dual using fun g : G.points K => G.exists_dual g.2
  have un (g) : ((X g).map T.κ')ᵀ * B * (X g).map T.κ = B := T.L_injective <| by
    simpa [← map_blocks, ← map_blocks', e, hB, blocks_intMap] using congr(($(mem_isometries.1 (u g).1)).map E.ι)
  choose x hx using fun g => isUnit_of_mul_isUnit_right (un g ▸ B.isUnit)
  have f (g) : Units.map T.L.toMonoidHom (x g) = ((γ g).map E.ι).toGL := Units.ext (by simp [hx, ← map_blocks, e])
  have b₁ : Bdd fun g => g.1.1 * (X g).map T.κ := .of_map T.isClosedEmbedding_L (b.map _ continuous_subtype_val (by simp [← map_blocks, e, coe_embed]))
  have b₂ : Bdd fun g => (g.1 * x g)⁻¹.1 := .of_map T.isClosedEmbedding_L (b.map _ (SpecialLinearGroup.isClosedEmbedding_val.continuous.matrix_adjugate) fun g => by
    rw [← Matrix.SpecialLinearGroup.coe_inv, _root_.mul_inv_rev, _root_.mul_inv_rev, Units.val_mul, map_mul, ← map_inv (T.embed G)]
    exact congrArg (·⁻¹.1 * T.L g.1⁻¹.1) (f g).symm)
  have b₃ : Bdd fun g => (h g).1 * (X g).map T.κ' := b₂.map (fun Y => (B.1 * Y * B⁻¹.1)ᵀ) (by fun_prop) fun g => transpose_injective <| by
    rw [transpose_transpose, B.mul_inv_eq_iff_eq_mul, Units.mul_inv_eq_iff_eq_mul]
    exact (un g).symm.trans (by simpa [mul_assoc, hx, hB] using congr(((X g).map T.κ')ᵀ * $(dual g) * (X g).map T.κ).symm)
  have fin (P : s) : (Set.range fun g => T.j (ev (X g) P)).Finite := by
    have := Module.Finite.of_basis T.b
    have c := (Algebra.leftMulMatrix T.b).toLinearMap.continuous_of_finiteDimensional.comp (continuous_poly P.1)
    refine finite_matrices E (b₁.map _ c fun g => ?_) (b₃.map _ c fun g => ?_) fun σ => ?_
    · simp [inv P P.2 K _ (G.points_le_scheme g.2), ← T.map_κ, map_ev]
    · simp [inv P P.2 K _ (G.points_le_scheme (m g)), ← T.map_κ', map_ev]
    change Bdd fun g => (E.σ σ).mapMatrix (T.j (ev (X g) P))
    induction P.1 using MvPolynomial.induction_on with
    | C a => simp only [eq_intCast, map_intCast]; exact .const _
    | add P Q p q => exact (p.prod q).map _ continuous_add fun _ => by simp only [map_add]
    | mul_X P a p =>
      refine (p.prod (bdd_unitary E (posDef_blocks G _) (fun g => (u g).1) σ)).map (fun x => x.1 * x.2.submatrix (a.1, ·) (a.2, ·)) (by fun_prop) fun g => ?_
      simp only [map_mul, ev_X, SpecialLinearGroup.coe_GL_coe_matrix, ← e]; rfl
  obtain ⟨r, o, b⟩ := b.descend (c := fun g (P : s) => T.j (ev (X g) P)) ((Set.Finite.pi' fin).subset (Set.range_subset_iff.2 fun g _ => ⟨g, rfl⟩))
  refine ⟨_, fun g => ⟨Subgroup.mul_mem _ (u g).1 (Subgroup.inv_mem _ (u (r g)).1),
    ⟨x g * (x (r g))⁻¹, G.scheme_eq_points.le (sep K _ (x (r g)) fun P m => ?_)⟩, ?_⟩, b⟩
  · rw [inv_mul_cancel_right, hx, hx, ← map_ev, ← map_ev]
    exact Algebra.leftMulMatrix_injective T.b (by rw [T.map_κ, T.map_κ, congrFun (o g) ⟨P, m⟩])
  · rw [map_mul, map_inv]
    exact Subtype.ext ((map_mul T.L _ _).trans congr(($(f g) * $(f (r g))⁻¹).1))

theorem exists_separated {Z} (c : IsCompact Z) : ∃ M ≠ 0, ∀ γ ∈ special E.Λ (G.posForm ⊗ₖ 1), modulo M γ.1 = 1 →
    ∀ g h, (T.embed G h)⁻¹ * γ.map E.ι * T.embed G g ∈ Z → γ.map E.ι ∈ (T.embed G).range := by
  obtain ⟨δ, mem, Y, k, m⟩ := T.cocompact G
  let Y' := (fun x : _ × _ × _ => x.1⁻¹ * x.2.1 * x.2.2) '' Y ×ˢ Z ×ˢ Y
  let J := {η // η ∈ special E.Λ (G.posForm ⊗ₖ 1) ∧ η.map E.ι ∈ Y'}
  have b : Bdd fun η : J => η.1.map E.ι := ⟨Y', (k.prod (c.prod k)).image (by fun_prop), (·.2.2)⟩
  have := finite_of_adjoint E (posDef_blocks G _) (fun η : J => adjoint_special η.2.1) (b.map _ continuous_subtype_val fun _ => rfl)
    (b.map _ (SpecialLinearGroup.isClosedEmbedding_val.continuous.matrix_adjugate) fun η => congrArg Subtype.val (map_inv (SpecialLinearGroup.map E.ι) η.1).symm) (bdd_unitary E (posDef_blocks G _) fun η : J => η.2.1)
  have := @Fintype.ofFinite J ((Set.finite_range_iff (Subtype.val_injective.comp Subtype.val_injective)).1 this)
  have (η : J) : ∃ M ≠ 0, ∀ δ ∈ T.Γ G, modulo M η.1.1 = modulo M δ.1 → η.1.map E.ι ∈ (T.embed G).range := by
    by_contra! no
    exact (no 1 one_ne_zero).choose_spec.2.2 (T.mem_range_of_modulo G fun M ne => (no M ne).imp fun _ h => ⟨h.1, h.2.1⟩)
  choose M ne sep using this
  refine ⟨∏ η, M η, Finset.prod_ne_zero_iff.2 fun η _ => ne η, fun γ u e g h z => ?_⟩
  let η : J := ⟨(δ h⁻¹)⁻¹ * γ * δ g⁻¹, mul_mem (mul_mem ((T.Γ G).inv_mem (mem _)).1 u) (mem _).1, (_, _, _), ⟨m h⁻¹, z, m g⁻¹⟩, by simp [mul_assoc]⟩
  replace e := modulo_mono (Finset.dvd_prod_of_mem M (Finset.mem_univ η)) e
  have : η.1 ∈ (T.embed G).range.comap (SpecialLinearGroup.map E.ι) := sep η _ (mul_mem (inv_mem (mem h⁻¹)) (mem g⁻¹)) <| by
    change modulo _ (_ * γ.1 * _) = modulo _ (_ * _)
    simp only [map_mul, e, mul_one]
  exact (mul_mem_cancel_left (Subgroup.mem_inf.1 (inv_mem (mem _))).2).1 ((mul_mem_cancel_right (Subgroup.mem_inf.1 (mem _)).2).1 this)

end Above
end ArthurParameters.Arithmetic
