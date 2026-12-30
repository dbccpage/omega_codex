import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AbstractCount.IntegralProjector
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical Matrix Topology
open AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.UnitaryFormCount Filter
noncomputable section
namespace ArtinGaloisProofs.B3abs
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {Γ₁ Γ' κ I : Type} [Group Γ₁] [Group Γ'] [Fintype κ] [DecidableEq κ]
  (Δ : Subgroup (Γ₁ × Γ')) (K K₁ : Subgroup Γ₁) (U' : Subgroup Γ')
  (τ₁ : Γ₁ → Matrix κ κ (OE E)) (τ' : Γ' → Matrix κ κ (OE E))
  [Fintype (LevelDoubleCosetQuotient Δ K₁ U')] [Finite (↥K₁ ⧸ K.subgroupOf K₁)]

abbrev dd : ℕ := Fintype.card (LevelDoubleCosetQuotient Δ K₁ U' × κ)
abbrev Lat (E : Cf p) : Type := Fin (dd (κ := κ) Δ K₁ U') → MonoidAlgebra (OE E) (↥K₁ ⧸ K.subgroupOf K₁)
variable [hN : (K.subgroupOf K₁).Normal]

def latticeCoordinates₂ (x : Lat (κ := κ) Δ K K₁ U' E) : LevelDoubleCosetQuotient Δ K₁ U' → (↥K₁ ⧸ K.subgroupOf K₁) → κ → Ql p :=
  fun q g i => ((x (Fintype.equivFin (LevelDoubleCosetQuotient Δ K₁ U' × κ) (q, i))).coeff g⁻¹ : Ql p)

def Psi : Lat (κ := κ) Δ K K₁ U' E →ₗ[OE E] Fn p Γ₁ Γ' κ where
  toFun x := ext Δ K K₁ U' τ₁ τ' (latticeCoordinates₂ Δ K K₁ U' x)
  map_add' x y := by rw [← map_add]; rfl
  map_smul' o x := by
    rw [RingHom.id_apply, Subring.smul_def, ← map_smul]
    rfl

variable {Δ K K₁ U' τ₁ τ'} (C : Cx Δ K K₁ U' τ₁ τ')
include C

omit C in
theorem Psi_apply (x : Lat (κ := κ) Δ K K₁ U' E) :
    Psi Δ K K₁ U' τ₁ τ' x = ext Δ K K₁ U' τ₁ τ' (latticeCoordinates₂ Δ K K₁ U' x) := rfl
theorem Psi_mem (x : Lat (κ := κ) Δ K K₁ U' E) : Psi Δ K K₁ U' τ₁ τ' x ∈ M Δ K U' τ₁ τ' := by
  rw [Psi_apply]; exact C.ext_mem _
theorem Psi_int (x : Lat (κ := κ) Δ K K₁ U' E) : IsInt E (Psi Δ K K₁ U' τ₁ τ' x) := by
  rw [Psi_apply]; exact C.ext_int fun q g i => SetLike.coe_mem _

theorem co_Psi (x : Lat (κ := κ) Δ K K₁ U' E) (q : LevelDoubleCosetQuotient Δ K₁ U') (g : ↥K₁ ⧸ K.subgroupOf K₁) (i : κ) :
    co Δ K K₁ U' τ₁ (Psi Δ K K₁ U' τ₁ τ' x) q g i =
      ((x (Fintype.equivFin (LevelDoubleCosetQuotient Δ K₁ U' × κ) (q, i))).coeff g⁻¹ : Ql p) := by
  rw [Psi_apply, C.co_ext]
  rfl

theorem Psi_inj : Function.Injective (Psi Δ K K₁ U' τ₁ τ') := fun x y h => by
  funext j
  obtain ⟨⟨q, i⟩, rfl⟩ := (Fintype.equivFin (LevelDoubleCosetQuotient Δ K₁ U' × κ)).surjective j
  apply MonoidAlgebra.ext
  refine Finsupp.ext fun g => ?_
  have := congrArg (fun f => co Δ K K₁ U' τ₁ f q g⁻¹ i) h
  simpa [co_Psi C] using this

theorem Psi_surj {f : Fn p Γ₁ Γ' κ} (hf : f ∈ M Δ K U' τ₁ τ') (hi : IsInt E f) :
    ∃ x, Psi Δ K K₁ U' τ₁ τ' x = f := by
  refine ⟨fun j => MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g =>
    ⟨co Δ K K₁ U' τ₁ f ((Fintype.equivFin (LevelDoubleCosetQuotient Δ K₁ U' × κ)).symm j).1 g⁻¹
      ((Fintype.equivFin (LevelDoubleCosetQuotient Δ K₁ U' × κ)).symm j).2, C.co_int hi _ _ _⟩), ?_⟩
  conv_rhs => rw [← C.ext_co hf]
  rw [Psi_apply]
  congr 1
  funext q g i
  simp [latticeCoordinates₂]

theorem Psi_of (h : ↥K₁ ⧸ K.subgroupOf K₁) (x : Lat (κ := κ) Δ K K₁ U' E) :
    Psi Δ K K₁ U' τ₁ τ' (MonoidAlgebra.of (OE E) _ h • x) = act τ₁ ((h.out : K₁) : Γ₁) (Psi Δ K K₁ U' τ₁ τ' x) := by
  have hm := Psi_mem C x
  conv_rhs => rw [← C.ext_co (C.act_mem h.out.2 hm)]
  rw [← C.ext_co (Psi_mem C (MonoidAlgebra.of (OE E) _ h • x))]
  congr 1
  funext q g i
  have e : co Δ K K₁ U' τ₁ (act τ₁ ((h.out : K₁) : Γ₁) (Psi Δ K K₁ U' τ₁ τ' x)) q g =
      co Δ K K₁ U' τ₁ (Psi Δ K K₁ U' τ₁ τ' x) q (g * h) := by
    show act τ₁ _ (act τ₁ _ _) q.out = act τ₁ _ _ q.out
    rw [C.act_mul g.out.2 h.out.2, ← Subgroup.coe_mul, C.act_mk (b := (g * h).out) (by simp) hm]
  rw [e, co_Psi C, co_Psi C, mul_inv_rev]
  simp only [Pi.smul_apply, smul_eq_mul, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul]

variable {J : I → Finset Γ'} {cf : I → Γ' → Matrix κ κ (OE E)} {c₀ : I → OE E}

theorem exists_e (fd : FiniteDimensional ℚ_[p] E) (hc : ∀ a ∈ K₁, ∀ b j, Commute (τ₁ a) (cf b j))
    (hT : ∀ f ∈ M Δ K U' τ₁ τ', ∀ b, T (J b) (cf b) f ∈ M Δ K U' τ₁ τ')
    (hsp : M Δ K U' τ₁ τ' ≤ Submodule.span (Ql p)
      {f | f ∈ M Δ K U' τ₁ τ' ∧ ∀ b, ∃ c : Ql p, T (J b) (cf b) f = c • f}) :
    ∃ e : Lat (κ := κ) Δ K K₁ U' E →ₗ[MonoidAlgebra (OE E) (↥K₁ ⧸ K.subgroupOf K₁)] Lat (κ := κ) Δ K K₁ U' E,
      e ∘ₗ e = e ∧ (∀ x, e x = x → Psi Δ K K₁ U' τ₁ τ' x ∈ Submodule.span (Ql p) (LinkedEigenforms Δ K U' τ₁ τ' J cf c₀)) ∧
      ∀ x, Psi Δ K K₁ U' τ₁ τ' x ∈ Submodule.span (Ql p) (LinkedEigenforms Δ K U' τ₁ τ' J cf c₀) → e x = x := by
  obtain ⟨Y, hY, hfix, hlim⟩ := exists_Y (c₀ := c₀) C hc hT hsp
  have hsub : Submodule.span (Ql p) (LinkedEigenforms Δ K U' τ₁ τ' J cf c₀) ≤ M Δ K U' τ₁ τ' := Submodule.span_le.2 fun f hf => hf.1
  have hex : ∀ x, ∃ y, Lim Y (Psi Δ K K₁ U' τ₁ τ' x) (Psi Δ K K₁ U' τ₁ τ' y) ∧
      Psi Δ K K₁ U' τ₁ τ' y ∈ Submodule.span (Ql p) (LinkedEigenforms Δ K U' τ₁ τ' J cf c₀) := fun x => by
    obtain ⟨g, hg, hl⟩ := hlim _ (Psi_mem C x)
    obtain ⟨y, rfl⟩ := Psi_surj C (hsub hg) (hl.int fd hY (Psi_int C x))
    exact ⟨y, hl, hg⟩
  choose e he he' using hex
  have uniq : ∀ {x y}, Lim Y (Psi Δ K K₁ U' τ₁ τ' x) (Psi Δ K K₁ U' τ₁ τ' y) → e x = y := fun {x y} h =>
    Psi_inj C (tendsto_nhds_unique (he x) h)
  have hadd : ∀ x y, e (x + y) = e x + e y := fun x y => uniq (by
    simpa only [map_add] using (he x).add (he y))
  have hO : ∀ (o : OE E) x, e (o • x) = o • e x := fun o x => uniq (by
    simpa only [map_smul, Subring.smul_def] using (he x).smul (o : Ql p))
  have hG : ∀ h x, e (MonoidAlgebra.of (OE E) _ h • x) = MonoidAlgebra.of (OE E) _ h • e x := fun h x => uniq (by
    rw [Psi_of C h x, Psi_of C h (e x)]
    exact (he x).act hY h.out.2)
  have hfx : ∀ x, Psi Δ K K₁ U' τ₁ τ' x ∈ Submodule.span (Ql p) (LinkedEigenforms Δ K U' τ₁ τ' J cf c₀) → e x = x :=
    fun x hx => uniq (hfix _ hx)
  refine ⟨{ toFun := e, map_add' := hadd, map_smul' := fun a x => ?_ },
    LinearMap.ext fun x => hfx _ (he' x), fun x hx => hx ▸ he' x, hfx⟩
  show e (a • x) = a • e x
  induction a using MonoidAlgebra.induction_on with
  | of h => exact hG h x
  | add a b ha hb => rw [add_smul, add_smul, hadd, ha, hb]
  | smul r a ha => rw [smul_assoc, smul_assoc, hO, ha]

omit hN in
theorem int_eigen {f₀ : Fn p Γ₁ Γ' κ} (hle : K ≤ K₁) (hf : IsIntegralForm₂ Δ K₁ U' τ₁ τ' 1 f₀) (h0 : f₀ ≠ 0)
    (he : ∀ b, IntegralOperator (J b) (cf b) f₀ = (c₀ b : Ql p) • f₀) :
    ∃ f : Fn p Γ₁ Γ' κ, f ≠ 0 ∧ IsInt E f ∧ f ∈ LinkedEigenforms Δ K U' τ₁ τ' J cf c₀ ∧ ∀ a ∈ K₁, act τ₁ a f = f := by
  obtain ⟨x₀, i₀, hz⟩ : ∃ x i, f₀ x i ≠ 0 := by
    by_contra h'
    push Not at h'
    exact h0 (funext fun x => funext (h' x))
  obtain ⟨lam, hlam⟩ : ∃ lam : Ql p →ₗ[E] E, lam (f₀ x₀ i₀) ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hz ((Module.forall_dual_apply_eq_zero_iff E _).1 h')
  let L : (κ → Ql p) → (κ → Ql p) := fun v i => ((lam (v i) : E) : Ql p)
  let f₁ : Fn p Γ₁ Γ' κ := fun x => L (f₀ x)
  have hL0 : ∀ (o : OE E) (z : Ql p), ((lam ((o : Ql p) * z) : E) : Ql p) = (o : Ql p) * ((lam z : E) : Ql p) :=
    fun o z => by
      have h1 : (o : Ql p) * z = (⟨(o : Ql p), (mem_coefficientRing_iff.1 o.2).1⟩ : E) • z := rfl
      rw [h1, map_smul]
      rfl
  have hL : ∀ (A : Matrix κ κ (OE E)) v, L (up A *ᵥ v) = up A *ᵥ L v := fun A v => by
    funext i
    show ((lam (∑ j, (A i j : Ql p) * v j) : E) : Ql p) = ∑ j, (A i j : Ql p) * ((lam (v j) : E) : Ql p)
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun j _ => hL0 _ _
  have hf₁ : IsIntegralForm₂ Δ K₁ U' τ₁ τ' 1 f₁ := ⟨fun δ hδ x => by simp [f₁, hf.1 δ hδ x], fun u hu v hv x => by
    have := hf.2 u hu v hv x
    simp only [Pi.one_apply, OneMemClass.coe_one, one_smul] at this ⊢
    show up (τ₁ u * τ' v) *ᵥ L (f₀ (x * (u, v))) = L (f₀ x)
    rw [← hL, this]⟩
  have he₁ : ∀ b, T (J b) (cf b) f₁ = (c₀ b : Ql p) • f₁ := fun b => by
    funext x i
    have h := congrArg (fun z => ((lam z : E) : Ql p)) (congrFun (congrFun (he b) x) i)
    simp only [Pi.smul_apply, smul_eq_mul, hL0] at h
    show (∑ j ∈ J b, up (cf b j) *ᵥ L (f₀ (x * (1, j)))) i = _
    simp only [← hL, Finset.sum_apply]
    refine Eq.trans ?_ h
    show (∑ j ∈ J b, ((lam ((up (cf b j) *ᵥ f₀ (x * (1, j))) i) : E) : Ql p)) = _
    rw [← AddSubmonoidClass.coe_finsetSum, ← map_sum, ← Finset.sum_apply]
    rfl
  have hM : f₁ ∈ M Δ K U' τ₁ τ' := ⟨hf₁.1, fun u hu => hf₁.2 u (hle hu)⟩
  have := Fintype.ofFinite (↥K₁ ⧸ K.subgroupOf K₁)
  choose N hN using fun z : LevelDoubleCosetQuotient Δ K₁ U' × (↥K₁ ⧸ K.subgroupOf K₁) × κ => scale (co Δ K K₁ U' τ₁ f₁ z.1 z.2.1 z.2.2)
  have hp : (p : Ql p) ≠ 0 := l_ne
  refine ⟨(p : Ql p) ^ (∑ z, N z) • f₁, ?_, ?_, ⟨Submodule.smul_mem _ _ hM, fun b => ⟨c₀ b, by simp, by
    rw [map_smul, he₁, smul_comm]⟩⟩, fun a ha => ?_⟩
  · intro h
    have h1 := congrFun (congrFun h x₀) i₀
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero, pow_eq_zero_iff', hp, false_and, false_or] at h1
    exact hlam (Subtype.ext h1)
  · rw [← C.ext_co hM, ← map_smul]
    refine C.ext_int fun q g i => mem_coefficientRing_iff.2 ⟨mul_mem (pow_mem (natCast_mem E p) _) ?_,
      hN (q, g, i) _ (Finset.single_le_sum (fun z _ => Nat.zero_le (N z)) (Finset.mem_univ (q, g, i)))⟩
    exact sum_mem fun j _ => mul_mem (mem_coefficientRing_iff.1 (τ₁ ((g.out : K₁) : Γ₁) i j).2).1 (lam _).2
  · rw [map_smul]
    congr 1
    funext x
    simpa [C.u1, act] using hf₁.2 a ha 1 (one_mem U') x

end ArtinGaloisProofs.B3abs
