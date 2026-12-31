import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.LocalComponents.PrincipalSeriesLine
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Kernels.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.FrameLevels
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors.LocalComponents
open Loc
open Op hiding Level
open Op.Cl (Cu rt hop rise cochainCoboundaryEnd)
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {U U' : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {π : Z.Form}

section
variable {E : PField p} [FiniteDimensional ℚ_[p] E] (Λ : Line E N) {M I : Type} [AddCommGroup M] [Module ℂ_[p] M]

theorem map_mean {F : _ → M} (h : IsLocallyConstant F) (l : M →ₗ[ℂ_[p]] ℂ_[p]) : l (Λ.mean F) = Λ.mean fun k => l (F k) := by
  obtain ⟨_, _, k, n, e⟩ := exists_sum Λ h
  rw [e l, e fun x => x]; simp

theorem mean_sum {F : I → _ → M} (h : ∀ i, IsLocallyConstant (F i)) (s : Finset I) (c : I → ℂ_[p]) :
    Λ.mean (fun k => ∑ i ∈ s, c i • F i k) = ∑ i ∈ s, c i • Λ.mean (F i) := by
  obtain ⟨_, _, k, n, e⟩ := exists_sum Λ (F := fun k (i : s) => F i k)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun k => (eventually_all.2 fun i : s => (h i).eventually_eq k).mono fun _ => funext)
  have e' (i : s) : Λ.mean (F i) = _ := e (· i)
  simp only [← Finset.sum_coe_sort s, e', e fun z => ∑ i : s, c i • z i, Finset.smul_sum, smul_comm (c _)]
  exact Finset.sum_comm

theorem lin_sum {R A A' : Type} [Semiring R] {_ : AddCommMonoid A} {_ : Module R A} {_ : AddCommMonoid A'} {_ : Module R A'} (l : A →ₗ[R] A')
    (s : Finset I) (c : I → R) (x : I → A) : l (∑ i ∈ s, c i • x i) = ∑ i ∈ s, c i • l (x i) := by simp

theorem locConst_orbit {R G H : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup H] [Module R H]
    (ρ : Representation R G H) {x} (h : ∀ᶠ g in 𝓝 1, ρ g x = x) : IsLocallyConstant (ρ · x) := (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
  rw [← map_mul_left_nhds_one, eventually_map]; exact h.mono fun g e => by simp [e]

end
section
variable {δ : Type} [Fintype δ] [DecidableEq δ] {V : GL (Fin N) K →* Matrix δ δ ℂ} {θ : AdelicCochain K N ℂ δ}

theorem class_le {H} (h : IsClass (IsComplexCochain V U) H θ) (le : U' ≤ U) : IsClass (IsComplexCochain V U') H θ :=
  Op.Cl.class_mono h fun _ k => ⟨k.nil, k.left, fun u m => k.right u (le m)⟩

theorem exists_small (o : IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N))) : ∃ U' ≤ U, IsNeat U' ∧ ∀ u ∈ U', ∀ w, cpt w u ∈ RamanujanSelberg.KO w N := by
  obtain ⟨W, le, h, J, m, l, -⟩ := Op.Cl.exists_neat_product_subgroup o (Op.Cl.nonempty_finitePlace K).some
  exact ⟨W, le, h, fun u k w => l w ((m u).1 k w)⟩

variable (V π) in
def classes : Submodule ℂ (AdelicCochain K N ℂ δ) where
  carrier := {θ | ∃ U, IsNeat U ∧ IsClass (IsComplexCochain V U) (eulerAt K π) θ}
  zero_mem' := let ⟨W, _, h, i⟩ := exists_small (K := K) (N := N) (U := ⊤) isOpen_univ; ⟨W, h, (Op.Cl.classes V _ h.isOpen i).zero_mem⟩
  smul_mem' := fun c _ ⟨_, n, a⟩ => let ⟨W, l, h, i⟩ := exists_small n.isOpen; ⟨W, h, (Op.Cl.classes V _ h.isOpen i).smul_mem c (class_le a l)⟩
  add_mem' := fun ⟨U, n, a⟩ ⟨U', n', b⟩ => let ⟨W, l, h, i⟩ := exists_small (U := U ⊓ U') (n.isOpen.inter n'.isOpen)
    ⟨W, h, (Op.Cl.classes V _ h.isOpen i).add_mem (class_le a (l.trans inf_le_left)) (class_le b (l.trans inf_le_right))⟩

theorem rt_mem_classes (h : θ ∈ classes π V) (g) : rt g θ ∈ classes π V := by
  obtain ⟨U, hU, h⟩ := h
  let D : Subgroup (FiniteAdelicGeneralLinear₂ K N) := .ofDiv {g | ∀ᶠ w in cofinite, cpt w g = 1} ⟨1, by simp⟩ (by
    simp only [Set.mem_setOf_eq]; exact fun _ a _ b => (a.and b).mono (by simp +contextual))
  obtain ⟨x, m, fin⟩ := mem_closure_iff.1 (Op.Cl.mem_of_parts (K := K) D.isClosed_topologicalClosure (a := g) fun w =>
    D.le_topologicalClosure ((eventually_cofinite_ne w).mono fun v n => by simp [n])) _ (hU.isOpen.preimage (continuous_const_mul g⁻¹)) (by simp)
  rw [show rt g θ = rt x θ from funext₂ fun t a => (h.mem.right _ m t (a * g)).symm.trans (congrArg (θ t) (by group))]
  obtain ⟨W, le, hW, -⟩ := exists_small (U := U.comap (MulAut.conj x⁻¹).toMonoidHom) (hU.isOpen.preimage (IsTopologicalGroup.continuous_conj _))
  have M {θ} (k : IsComplexCochain V U θ) : IsComplexCochain V W (rt x θ) :=
    ⟨by ext1; simp [rt, k.nil], by simp [rt, mul_assoc, k.left], fun u m t a => by simpa [rt, mul_assoc] using k.right _ (le m) t (a * x)⟩
  have c (θ : AdelicCochain K N ℂ δ) : cob (rt x θ) = rt x (cob θ) := Op.Cl.cob_hom (fun (f : FiniteAdelicGeneralLinear₂ K N → δ → ℂ) a => f (a * x)) (fun _ _ => rfl) θ
  refine ⟨W, hW, M h.mem, fun t l => by ext1; simp [rt, h.deg t l], by rw [c, h.closed, map_zero], ?_⟩
  filter_upwards [h.eig, fin] with w a b ϖ u j l
  obtain ⟨n, β, m, e⟩ := a ϖ u j l
  refine ⟨n, _, M m, ?_⟩
  rw [c, e, Op.Cl.iter_sph, Op.Cl.iter_sph]
  refine LinearMap.congr_fun (Commute.pow_right (a := rt x) (.sub_right (.sum_right _ _ _ fun g _ => ?_) ((Commute.one_right _).smul_right _)) n).eq θ
  exact LinearMap.ext fun θ => funext₂ fun t a => congrArg (θ t) ((Op.Cl.commute_localEmbedding₃ b g.out).right_comm a)

theorem exists_cl (C : Cu V π) (x) : ∃ θ : classes π V, C.cl θ = x := by
  obtain ⟨U, le, h, -⟩ := exists_small (C.smooth x)
  obtain ⟨θ, k, e⟩ := (Set.ext_iff.1 (C.image _ h) x).2 le
  exact ⟨⟨θ, U, h, k⟩, e⟩

end
variable {B : Base p} {𝔰 : Fam.Source B} [Algebra B.F₀ K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] (X : Frame 𝔰.Q K 𝒦) (𝒱 : Weight N) {hU : IsNeat U} {ϰ : U →* ℂ_[p]ˣ}

def sh : Representation ℂ_[p] (FiniteAdelicGeneralLinear₂ K N) (AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)) where
  toFun g := ⟨⟨shift X g, fun _ _ => funext₂ fun _ _ => add_vecMul _ _ _⟩, fun c _ => funext₂ fun _ _ => smul_vecMul c _ _⟩
  map_one' := LinearMap.ext fun _ => funext₂ fun _ _ => by simp [shift]
  map_mul' _ _ := LinearMap.ext fun _ => funext₂ fun _ _ => by simp [shift, mul_assoc]

theorem sh_apply (g θ t a) : sh X 𝒱 g θ t a = θ t (a * g) ᵥ* X.rep 𝒱 g⁻¹ := rfl

theorem sh_sum (g) {I : Type} (s : Finset I) (c : I → ℂ_[p]) (x : I → AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)) :
    sh X 𝒱 g (∑ i ∈ s, c i • x i) = ∑ i ∈ s, c i • sh X 𝒱 g (x i) := lin_sum _ s c x

theorem sh_rise (g θ) : sh X 𝒱 g (rise 𝔰.Q.ι (X.rep 𝒱) θ) = rise 𝔰.Q.ι (X.rep 𝒱) (rt g θ) := funext₂ fun t a => by
  rw [sh_apply, rise, vecMul_vecMul, ← map_mul, mul_inv_cancel_right]; rfl

def smooth : Submodule ℂ_[p] (AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)) where
  carrier := {θ | θ [] = 0 ∧ (∀ γ s a, θ (s.map (γ * ·)) (iK K N γ * a) = θ s a) ∧ IsLocallyConstant (sh X 𝒱 · θ)}
  zero_mem' := ⟨rfl, fun _ _ _ => rfl, .of_constant _ fun a b => (sh X 𝒱 a).map_zero.trans (sh X 𝒱 b).map_zero.symm⟩
  add_mem' a b := ⟨by simp [a.1, b.1], by simp [a.2.1, b.2.1], by simp only [map_add]; exact a.2.2.add b.2.2⟩
  smul_mem' c _ a := ⟨by simp [a.1], by simp [a.2.1], by simp only [map_smul]; exact a.2.2.comp (c • ·)⟩

def riseSemilinearMap : AdelicCochain K N ℂ (AllEmbeddings 𝒦 → 𝒱.d) →ₛₗ[𝔰.Q.ι] AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d) where
  toFun := rise 𝔰.Q.ι (X.rep 𝒱)
  map_add' _ _ := funext₂ fun _ _ => by simp [rise, add_vecMul]
  map_smul' c θ := funext₂ fun t a => (congrArg (· ᵥ* X.rep 𝒱 a) (funext fun i => 𝔰.Q.ι.map_mul c (θ t a i))).trans (smul_vecMul (𝔰.Q.ι c) (𝔰.Q.ι ∘ θ t a) _)

variable {X 𝒱} {θ : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)}

theorem right_iff (u : U) : (∀ t a, θ t (a * u) = θ t a ᵥ* (X.level 𝒱 hU ϰ).σ u) ↔ sh X 𝒱 u θ = (ϰ u).1 • θ := by
  show (∀ t a, _ = θ t a ᵥ* ((ϰ u).1 • X.rep 𝒱 u)) ↔ _
  refine ⟨fun h => funext₂ fun t a => by simp [sh_apply, h, ← map_mul, vecMul_smul, smul_vecMul], fun h t a => ?_⟩
  simpa [sh_apply, ← map_mul, vecMul_smul, smul_vecMul] using congrArg (fun θ => θ t a ᵥ* X.rep 𝒱 u) h

theorem mem_smooth (h : (X.level 𝒱 hU 1).IsCo θ) : θ ∈ smooth X 𝒱 := ⟨h.nil, h.left, locConst_orbit _ <|
  eventually_of_mem (hU.isOpen.mem_nhds U.one_mem) fun u m => ((right_iff ⟨u, m⟩).1 (h.right ⟨u, m⟩)).trans (one_smul ℂ_[p] _)⟩

theorem of_exact (h : Exact (X.level 𝒱 hU 1).IsCo θ) (g) : sh X 𝒱 g θ ∈ (smooth X 𝒱).map cochainCoboundaryEnd := by
  obtain ⟨β, h, rfl⟩ := h
  refine ⟨sh X 𝒱 g β, ⟨by ext1; simp [sh_apply, h.nil], by simp [sh_apply, mul_assoc, h.left], ?_⟩,
    Op.Cl.cob_hom (fun (f : FiniteAdelicGeneralLinear₂ K N → _ → ℂ_[p]) a => f (a * g) ᵥ* X.rep 𝒱 g⁻¹) (fun _ _ => funext fun _ => add_vecMul _ _ _) β⟩
  simpa [Function.comp_def] using (mem_smooth h).2.2.comp_continuous (continuous_mul_const g)

theorem to_exact (sm : IsLocallyConstant ϰ) (m : θ ∈ (smooth X 𝒱).map cochainCoboundaryEnd) (h : (X.level 𝒱 hU ϰ).IsCo θ) : Exact (X.level 𝒱 hU ϰ).IsCo θ := by
  obtain ⟨β, k, e⟩ := m
  obtain ⟨U₁, h₁, fin⟩ := Op.Cl.exists_finer X 𝒱 hU sm
  let W : Subgroup (FiniteAdelicGeneralLinear₂ K N) := ⟨⟨⟨{g | sh X 𝒱 g β = β}, by simp +contextual⟩, by simp⟩,
    fun {a} h => (congrArg _ (Eq.symm h)).trans ((sh X 𝒱).inv_self_apply a β)⟩
  exact fin.of_exact h ((Op.Cl.finer X 𝒱 (Op.Cl.isNeat_of_le_of_isOpen h₁ (inf_le_left (b := W)) (h₁.isOpen.inter (k.2.2 {β}))) fun u m => ⟨m.1, rfl⟩).of_exact
    (fin.isCo h) ⟨β, ⟨k.1, k.2.1, fun u => (right_iff u).2 (u.2.2.trans (one_smul ℂ_[p] _).symm)⟩, e⟩)

variable (C : Cu (complexTwistedRep X.emb 𝒱 0) π)

theorem exists_coef (h : ClassOf X hU 1 π θ) (ξ : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d) →ₗ[ℂ_[p]] ℂ_[p]) (hξ : ∀ θ ∈ (smooth X 𝒱).map cochainCoboundaryEnd, ξ θ = 0) :
    ∃ (n : ℕ) (c : Fin n → ℂ_[p]) (x : Fin n → C.H) (μ : C.H →ₛₗ[𝔰.Q.ι] ℂ_[p]), ∀ g, ξ (sh X 𝒱 g θ) = ∑ i, c i • μ (C.ρ g (x i)) := by
  obtain ⟨n, c, β, -, hβ, ex⟩ := C.exists_sum (Op.Cl.fits_one X 𝒱 hU) (Op.Cl.twists_one X 𝒱 _) h
  obtain ⟨s, hs⟩ := (C.cl ∘ₗ (classes π (complexTwistedRep X.emb 𝒱 0)).subtype).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (exists_cl C))
  refine ⟨n, c, fun i => C.cl (β i), ξ.comp ((riseSemilinearMap X 𝒱).comp (Submodule.subtype _ ∘ₗ s)), fun g => ?_⟩
  have := hξ _ (of_exact ex g)
  rw [(sh X 𝒱 g).map_sub, ξ.map_sub, sh_sum, lin_sum, sub_eq_zero] at this
  simp only [sh_rise] at this
  refine this.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  obtain ⟨W, hW, k⟩ := sub_mem (rt_mem_classes ⟨U, hU, hβ i⟩ g) (s (C.ρ g (C.cl (β i)))).2
  have : ξ (sh X 𝒱 1 (riseSemilinearMap X 𝒱 _)) = 0 := hξ _ (of_exact ((Op.Cl.fits_one X 𝒱 hW).exact_rise.2 ((C.ker W hW _ k).1 (by
    rw [map_sub, C.smul U hU _ (hβ i), sub_eq_zero]; exact (LinearMap.congr_fun hs _).symm))) 1)
  rw [(sh X 𝒱).map_one, Module.End.one_apply, (riseSemilinearMap X 𝒱).map_sub, ξ.map_sub, sub_eq_zero] at this
  exact this

theorem continuous_atP (v) : Continuous (atP (N := N) X v) := (AdelicRules.continuous_localEmbedding₅ _).comp (Continuous.units_map _ (continuous_id.matrix_map
  ((X.iso v).toEquiv.continuous_symm_iff.2 (X.homeo v).isOpenMap)))

theorem hasSph {v} {Λ : Line (𝒦 v) N} {η ω} (M : IsMult 𝔰.Q.ι (C.ρ.comp (atP X v)) η) (sph : Λ.IsSph η ω) : HasSph X 𝒱 π Λ ω := by
  intro U U' hU hU' ϰ ϰ' sm sm' θ h s x hx
  refine to_exact sm' ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun ξ hξ => ?_)
  obtain ⟨U₁, h₁, fin⟩ := Op.Cl.exists_finer X 𝒱 hU sm
  have lc : IsLocallyConstant fun k => sh X 𝒱 (atP X v k) θ := (mem_smooth (fin.isCo h.mem)).2.2.comp_continuous (continuous_atP v)
  have S g θ : shift X g θ = sh X 𝒱 g θ := rfl
  trans ∑ g ∈ x.support, x g • Λ.mean fun k => ξ (sh X 𝒱 (atP X v (onSide s g k)) θ)
  · have lc' g : IsLocallyConstant fun k => sh X 𝒱 (atP X v k) (sh X 𝒱 (atP X v g) θ) := by
      simpa [Function.comp_def] using lc.comp_continuous (continuous_mul_const g)
    cases s <;> simp only [cond_true, cond_false, comb, Finsupp.sum, S, sh_sum, lin_sum ξ, onSide, MonoidHom.map_mul, Module.End.mul_apply]
    · exact Finset.sum_congr rfl fun g _ => congrArg _ (map_mean Λ lc (ξ ∘ₗ sh X 𝒱 (atP X v g)))
    · simp only [mean_sum Λ lc', lin_sum ξ, map_mean Λ (lc' _)]
  obtain ⟨n, c, y, μ, e⟩ := exists_coef C (Op.Cl.class_mono h fun _ => fin.isCo) ξ ((Submodule.mem_dualAnnihilator _).1 hξ)
  have lc g i : IsLocallyConstant fun k => μ (C.ρ (atP X v (onSide s g k)) (y i)) :=
    ((M.smooth (y i)).comp μ).comp_continuous (f := onSide s g) (by cases s; exacts [continuous_const_mul g, continuous_mul_const g])
  simp only [e, mean_sum Λ (lc _), Finset.smul_sum, smul_comm (x _) (c _)]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => Finset.smul_sum.symm.trans (smul_eq_zero_of_right _ (M.follows sph μ (y i) s x hx))

theorem exists_class (int : ∀ u ∈ U, ∀ w, cpt w u ∈ RamanujanSelberg.KO w N) (sm : IsLocallyConstant ϰ) {x} (x0 : x ≠ 0)
    (eig : ∀ u : U, ∃ c, 𝔰.Q.ι c = ϰ u ∧ C.ρ u x = c • x) : ∃ θ, ClassOf X hU ϰ π θ ∧ ¬ Exact (X.level 𝒱 hU ϰ).IsCo θ := by
  choose c hc eig using eig
  have o : IsOpen (ϰ.ker.map U.subtype : Set (FiniteAdelicGeneralLinear₂ K N)) := hU.isOpen.isOpenMap_subtype_val _ (sm {1})
  obtain ⟨θ, ⟨W, hW, h⟩, ne, eig⟩ : ∃ θ ∈ classes π (complexTwistedRep X.emb 𝒱 0), C.cl θ ≠ 0 ∧ ∀ u : U, sh X 𝒱 u (riseSemilinearMap X 𝒱 θ) = (ϰ u).1 • riseSemilinearMap X 𝒱 θ := by
    obtain ⟨⟨θ, W, hW, h⟩, rfl⟩ := exists_cl C x
    obtain ⟨I, _, _, g, hg⟩ := Op.Cl.exists_mean (V := W ⊓ ϰ.ker.map U.subtype) hU.compact (hW.isOpen.inter o)
    have c0 u : c u ≠ 0 := ne_zero_of_map ((hc u).trans_ne (Units.ne_zero _))
    refine ⟨∑ i, (c (g i))⁻¹ • rt (g i).1 θ, sum_mem fun i _ => Submodule.smul_mem _ _ (rt_mem_classes ⟨W, hW, h⟩ _), ?_, fun u => ?_⟩
    · dsimp only at eig x0
      simp [C.smul W hW θ h, eig, c0, ← Nat.cast_smul_eq_nsmul ℂ, x0]
    have S g θ : riseSemilinearMap X 𝒱 (rt g θ) = sh X 𝒱 g (riseSemilinearMap X 𝒱 θ) := (sh_rise X 𝒱 g θ).symm
    simp only [map_sum (riseSemilinearMap X 𝒱), (riseSemilinearMap X 𝒱).map_smulₛₗ, map_inv₀, hc]
    have := hg (fun k => (ϰ k).1⁻¹ • riseSemilinearMap X 𝒱 (rt k.1 θ)) (fun a b m => by
      rw [ϰ.map_mul, show ϰ b = 1 from (Subgroup.mem_map_iff_mem U.subtype_injective).1 m.2, mul_one]
      exact congrArg (_ • riseSemilinearMap X 𝒱 ·) (funext₂ fun t y => (congrArg (θ t) (mul_assoc _ _ _).symm).trans (h.mem.right _ m.1 t _))) u
    conv_rhs => rw [← this]
    simp only [S, sh_sum, Finset.smul_sum, Subgroup.coe_mul, map_mul, Module.End.mul_apply, smul_smul, Units.val_mul, mul_inv,
      mul_inv_cancel_left₀ (ϰ u).ne_zero]
  have h₁ := Op.Cl.isNeat_of_le_of_isOpen hW (inf_le_left (b := ϰ.ker.map U.subtype)) (hW.isOpen.inter o)
  replace h := class_le h (inf_le_left (b := ϰ.ker.map U.subtype))
  have fin := Op.Cl.finer X 𝒱 (hU := hU) (ϰ := ϰ) h₁ (by rintro _ ⟨-, u, h, rfl⟩; exact ⟨u.2, h⟩)
  have k := (Op.Cl.fits_one X 𝒱 h₁).isClass_rise (Op.Cl.twists_one X 𝒱 _) h
  have co : (X.level 𝒱 hU ϰ).IsCo (riseSemilinearMap X 𝒱 θ) := ⟨k.mem.nil, k.mem.left, fun u => (right_iff u).2 (eig u)⟩
  refine ⟨_, ⟨co, k.deg, k.closed, ?_⟩, fun e => ne ((C.ker _ h₁ θ h).2 ((Op.Cl.fits_one X 𝒱 h₁).exact_rise.1 (fin.exact e)))⟩
  filter_upwards [k.eig, Op.Cl.eventually_tame X, Op.Cl.eventually_jF_mem (h₁.isOpen.mem_nhds (one_mem _))] with w a tm ko ϖ u j l
  refine (a ϖ u j l).imp fun n => fin.of_exact (Function.Iterate.rec _ co (fun β b => ?_) n)
  rw [Op.Cl.sph_eq]
  refine ⟨by ext1; simp [Op.Cl.heckeOperator_apply₂, b.nil], by simp [Op.Cl.heckeOperator_apply₂, mul_assoc, b.left],
    fun u => Op.Cl.heckeOperator_mul_right₃ (fun g m t a => ?_) (int u u.2 w) (b.right u) _ _⟩
  simpa [sh_apply, Op.Cl.rep_jF_inv_eq_one X 𝒱 tm] using congrFun₂ ((right_iff ⟨_, ko g m⟩).1 ((fin.isCo b).right ⟨_, ko g m⟩)) t a

end ArtinSoluble.L.Multivectors.LocalComponents
