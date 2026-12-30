import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LeafMonodromyStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Filter Topology Submodule Module Descent Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism AnabelianReciprocityLaw.DeRham

variable {p g : ℕ} [Fact p.Prime]

namespace HodgeTate

theorem continuousOn_of_cocycle {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace A]
    {U : OpenSubgroup G} {c : G → A} (F : G → A → A) (hF : ∀ g, Continuous (F g)) (one : ContinuousAt c 1)
    (mul : ∀ g ∈ U, ∀ h ∈ U, c (g * h) = F g (c h)) : ContinuousOn c U := fun g hg => by
  have : ContinuousAt (fun x => F g (c (g⁻¹ * x))) g :=
    (hF g).continuousAt.comp (one.comp_of_eq (continuous_const_mul g⁻¹).continuousAt (inv_mul_cancel g))
  refine this.continuousWithinAt.congr_of_mem (fun x hx => ?_) hg
  rw [← mul g hg _ (mul_mem (inv_mem hg) hx), mul_inv_cancel_left]

theorem exists_mul_mem_polar {k F L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
    [IsFunctionField k F] [Field L] [Algebra k L] [IsFunctionField k L] (φ : F →ₐ[k] L)
    (unramified : ∀ w : Place k L, w.ramificationIndex φ = 1) {t r f : F} (pencil : IsCanonicalPencil k t r)
    (hg : 2 ≤ genus k F) {z : L} (z0 : z ≠ 0) {n : ℕ} (hn : n ≠ 0) (hf : φ f = z ^ n) :
    ∃ u ≠ 0, φ u * z ∈ polar k (φ t) := by
  have := IsParameter.of_transcendental (pencil.map φ unramified).transcendental
  have ord (w : Place k L) (x) : (w.comap φ).ord x = w.ord (φ x) := by simp [w.ord_map, unramified]
  obtain ⟨R, hR⟩ : ∃ R : Divisor k F, ∀ w : Place k L, R (w.comap φ) = w.ord z :=
    ⟨(principalDivisor k f).mapRange (· / (n : ℤ)) (by simp), by simp [ord, hf, hn]⟩
  have zero : R.degree = 0 := by
    have : n • R = principalDivisor k f := Finsupp.ext ((Place.comap_surjective φ).forall.2 (by simp [hR, ord, hf]))
    simpa [degree_principalDivisor, hn] using congrArg Finsupp.degree this
  have degree := degree_canonicalDivisor pencil.transcendental
  have rank := riemannRoch pencil.transcendental (R + (principalDivisor k t)⁻)
  rw [pencil.divisor_eq, map_add, degree_principalDivisor] at degree
  rw [map_add] at rank
  obtain ⟨u, hu, u0⟩ := (sections (R + (principalDivisor k t)⁻)).ne_bot_iff.1 (one_le_finrank_iff.1 (by omega))
  refine ⟨u, u0, polar_eq_sections.ge (mem_sections.2 (.inr fun w => ?_))⟩
  have := (mem_sections.1 hu).resolve_left u0 (w.comap φ)
  rw [Finsupp.add_apply, negPart_principalDivisor_apply, hR, ord, ord] at this
  rwa [w.ord_mul ((map_ne_zero φ).2 u0) z0, negPart_principalDivisor_apply, add_assoc]

variable {P : ProfiniteGrp.{0}} (Y : Curve p (PadicAlgCl p) P) {ψ : Character p P} {M : OpenNormalSubgroup P}
  {β : P → ℂ_[p]}

theorem exists_eigenfunction (hψ : IsOpen (ψ.ker : Set P)) :
    ∃ z : Y.E, z ≠ 0 ∧ ∀ γ, (ψ γ : PadicAlgCl p) • γ • z = z := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Gal(Y.E/Y.F) ≃ₜ* P, ∀ σ y, ρ σ • y = σ y := ⟨_, Levels.galoisEquiv_symm_smul Y.F Y.isOpen⟩
  obtain ⟨z, z0, hz⟩ := Forms.Rigidity.exists_coboundary (fun σ => algebraMap (PadicAlgCl p) Y.E (ψ (ρ σ)))
    (fun σ τ => by rw [← hρ, smul_algebraMap, map_mul, map_mul, Units.val_mul, map_mul, mul_comm]) <| by
      filter_upwards [(hψ.preimage (map_continuous ρ)).mem_nhds (x := 1) (by simp)] with σ (h : ψ (ρ σ) = 1)
      simp [h]
  exact ⟨z, z0, ρ.surjective.forall.2 fun σ => by rw [hρ, Algebra.smul_def, mul_comm, hz]⟩

theorem tendsToOne : TendsToOne (𝓝 1) (localAut Y) := ⟨.of_forall fun _ => Y.continuous_aut _, (isLocalAction Y).1⟩

def translate (σ : LocalGroup p) (β : P → ℂ_[p]) (γ : P) : ℂ_[p] := act σ (β ((localAut Y σ)⁻¹ γ))

@[simp] theorem translate_apply (σ : LocalGroup p) (γ : P) : translate Y σ β (localAut Y σ γ) = act σ (β γ) := by
  simp [translate]

theorem isCharacter_translate (hβ : IsCharacter M.toSubgroup β) :
    ∀ᶠ σ in 𝓝 1, IsCharacter M.toSubgroup (translate Y σ β) := by
  filter_upwards [(tendsToOne Y).inv.1, (tendsToOne Y).inv.eventually_mem_iff (V := M.toSubgroup) M.isOpen] with σ cont iff
  exact ⟨(continuous_act σ).comp_continuousOn (hβ.1.comp cont.continuousOn fun γ => (iff γ).1), fun a ha b hb => by
    simp only [translate, map_mul, hβ.2 _ ((iff a).1 ha) _ ((iff b).1 hb), map_add]⟩

theorem continuousAt_translate (hβ : IsCharacter M.toSubgroup β) {γ : P} (hγ : γ ∈ M) :
    ContinuousAt (translate Y · β γ) 1 := by
  have : Tendsto (fun σ => γ⁻¹ * (localAut Y σ)⁻¹ γ) (𝓝 1) (𝓝 1) := fun _ hU =>
    ((tendsToOne Y).inv.eventually_mem_nhds hU).mono fun _ h => h γ
  replace := this.const_mul γ
  simp only [mul_inv_cancel_left, mul_one] at this
  have := (continuous_act_prod.tendsto _).comp
    (tendsto_id.prodMk_nhds ((hβ.1.continuousAt (M.isOpen.mem_nhds hγ)).tendsto.comp this))
  exact continuousAt_of_tendsto_nhds this

variable [RiemannExistence] (hP : IsProSurfaceGroup p g P)
include hP

variable (M) in
theorem exists_invariant_basis : ∃ (ι : Type) (_ : Fintype ι) (b : ι → P → ℂ_[p]),
    (∀ i, IsSemiInvariant (localAut Y) M.toSubgroup 1 (b i)) ∧ LinearIndependent ℂ_[p] (fun i (γ : M.toSubgroup) => b i γ) ∧
      ∀ β ∈ weightZero (localAut Y) M.toSubgroup, ∃ x : ι → ℂ_[p], ∀ γ ∈ M, ∑ i, x i * b i γ = β γ := by
  obtain ⟨e, a, dual⟩ := Y.exists_isDualBasis hP.1 M.toOpenSubgroup
  let res := LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : M.toSubgroup → P)
  obtain ⟨ι, b, -, eq, independent⟩ :=
    exists_linearIndependent' ℂ_[p] fun b : {β | IsSemiInvariant (localAut Y) M.toSubgroup 1 β} => res b
  have := independent.finite_of_le_span_finite _ (Set.range fun j => res fun γ => padic ℂ_[p] (a j γ)) <|
    Set.range_subset_iff.2 fun i => (mem_span_range_iff_exists_fun ℂ_[p]).2 ⟨fun j => (b i).1 (e j), funext fun γ => by
      simpa [res] using (dual.padic ℂ_[p]).eq_sum (b i).2.1 γ γ.2⟩
  have := Fintype.ofFinite ι
  refine ⟨ι, this, fun i => b i, fun i => (b i).2, independent, fun β hβ => ?_⟩
  obtain ⟨x, hx⟩ := (mem_span_range_iff_exists_fun ℂ_[p]).1 <| eq.ge <|
    Set.image_eq_range res _ ▸ apply_mem_span_image_of_mem_span res hβ
  exact ⟨x, fun γ hγ => by simpa [res] using congrFun hx ⟨γ, hγ⟩⟩

theorem exists_weight_one (tate : AxSenTate p) (hβ : IsCharacter M.toSubgroup β)
    (h : ∀ᶠ σ in 𝓝 1, cyclotomicValue σ • translate Y σ β - β ∈ weightZero (localAut Y) M.toSubgroup) :
    ∃ b ∈ weightZero (localAut Y) M.toSubgroup,
      IsSemiInvariant (localAut Y) M.toSubgroup (fun σ => (cyclotomicValue σ)⁻¹) (β - b) := by
  obtain ⟨ι, _, b, invariant, independent, spans⟩ := exists_invariant_basis Y M hP
  obtain ⟨G, hG⟩ := eventually_nhds_one_iff.1 <| h.and <|
    (eventually_map.1 (Y.eventually_mem_galois.filter_mono localGalois_le_globalGalois)).and <|
      (eventually_mem_iff ((isLocalAction Y).1 M)).and (eventually_all.2 fun i => (invariant i).2)
  choose mem galois iff fixed using hG
  choose! x hx using fun σ hσ => spans _ (mem σ hσ)
  have key {σ} (hσ : σ ∈ G) {γ} (hγ : γ ∈ M) :
      ∑ i, x σ i * b i (localAut Y σ γ) = cyclotomicValue σ * act σ (β γ) - β (localAut Y σ γ) := by
    simpa using hx σ hσ _ ((iff σ hσ γ).1 hγ)
  have sum {σ} (hσ : σ ∈ G) {γ} (hγ : γ ∈ M) (z : ι → ℂ_[p]) :
      ∑ i, cyclotomic σ • act σ (z i) * b i (localAut Y σ γ) = cyclotomicValue σ * act σ (∑ i, z i * b i γ) := by
    simp only [map_sum, map_mul, fixed σ hσ _ γ hγ, Finset.mul_sum, Algebra.smul_def, cyclotomicValue, Pi.one_apply,
      one_mul, mul_assoc]
  have cocycle i σ (hσ : σ ∈ G) τ (hτ : τ ∈ G) : x (σ * τ) i = x σ i + cyclotomic σ • act σ (x τ i) := by
    refine Fintype.linearIndependent_iffₛ.1 independent (x (σ * τ)) (fun i => x σ i + cyclotomic σ • act σ (x τ i))
      (funext fun ⟨γ, hγ⟩ => ?_) i
    obtain ⟨γ, rfl⟩ := (localAut Y (σ * τ)).surjective γ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    replace hγ := (iff _ (mul_mem hσ hτ) γ).2 hγ
    rw [key (mul_mem hσ hτ) hγ, show localAut Y (σ * τ) = localAut Y σ * localAut Y τ from
      Y.aut_mul (galois σ hσ) (galois τ hτ), MulAut.mul_apply, key hσ ((iff τ hτ γ).1 hγ), sum hσ ((iff τ hτ γ).1 hγ), key hτ hγ]
    simp only [cyclotomicValue, cyclotomic_mul, map_mul, map_sub, act_algebraMap, act_mul]
    ring
  have cont : ContinuousAt x 1 := by
    refine (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2
      independent.fintypeLinearCombination_injective)).isInducing.continuousAt_iff.2 (continuousAt_pi.2 fun γ => ?_)
    refine ((((continuous_algebraMap _ ℂ_[p]).comp continuous_cyclotomic).continuousAt.mul
      (continuousAt_translate Y hβ γ.2)).sub (continuousAt_const (y := β γ))).congr ?_
    filter_upwards [G.mem_nhds_one] with σ hσ
    simpa [Fintype.linearCombination_apply, cyclotomicValue, -algebraMap_smul] using (hx σ hσ γ γ.2).symm
  choose z hz using fun i => tate.cocycle G 1 (x · i) one_ne_zero
    (continuousOn_of_cocycle (fun σ y => x σ i + cyclotomic σ • act σ y)
      (fun σ => continuous_const.add ((continuous_act σ).const_smul (cyclotomic σ))) (continuousAt_pi.1 cont i) (cocycle i))
    (by simpa only [zpow_one] using cocycle i)
  have zero : ∑ i, z i • b i ∈ weightZero (localAut Y) M.toSubgroup := sum_mem fun i _ => smul_mem _ _ (subset_span (invariant i))
  refine ⟨_, zero, sub_eq_add_neg β _ ▸ hβ.add (isCharacter_of_mem (neg_mem zero)), ?_⟩
  filter_upwards [G.mem_nhds_one] with σ hσ γ hγ
  have := key hσ hγ
  simp only [hz _ σ hσ, zpow_one, sub_mul, Finset.sum_sub_distrib, sum hσ hγ] at this
  rw [eq_inv_mul_iff_mul_eq₀ (show cyclotomicValue σ ≠ 0 from (map_ne_zero _).2 (cyclotomic_ne_zero σ))]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub]
  linear_combination -this

variable {t r : Y.F} (pencil : IsCanonicalPencil (PadicAlgCl p) t r)

theorem exists_eigenform (hg : 2 ≤ g) (hψ : IsOpen (ψ.ker : Set P)) :
    ∃ y ∈ (Y.toCover hP.1 pencil).forms ⟨⟨ψ.ker, hψ⟩, ψ.normal_ker⟩, y ≠ 0 ∧ ∀ γ, (ψ γ : PadicAlgCl p) • γ • y = y := by
  let V : OpenSubgroup P := ⟨ψ.ker, hψ⟩
  have := ψ.ker.quotient_finite_of_isOpen hψ
  obtain ⟨z, z0, hz⟩ := exists_eigenfunction Y hψ
  have mem : z ∈ Y.cover V.toSubgroup := Y.mem_cover.2 fun γ (hγ : ψ γ = 1) => by simpa [hγ] using hz γ
  have pow : z ^ ψ.ker.index ∈ Y.F := Y.mem_level_top.2 fun γ => by
    conv_rhs => rw [← hz γ, _root_.smul_pow, ← Units.val_pow_eq_pow_val, ← map_pow, MonoidHom.mem_ker.1 (ψ.ker.pow_index_mem γ)]
    simp
  have := Y.isFunctionField_cover V
  obtain ⟨u, u0, hu⟩ := exists_mul_mem_polar (k := PadicAlgCl p) (F := Y.F) (L := Y.cover V.toSubgroup) _
    (Y.ramificationIndex_cover V) pencil (hg.trans (Y.genus_eq hP).ge)
    (z := ⟨z, mem⟩) (f := ⟨_, pow⟩) (by simpa [Subtype.ext_iff]) ψ.ker.index_ne_zero_of_finite rfl
  exact ⟨u * z, ⟨_, hu, rfl⟩, mul_ne_zero (by simpa) z0, fun γ => by
    rw [smul_mul', Y.mem_level_top.1 u.2, ← mul_smul_comm, hz]⟩

variable {Y hP pencil} {B : Type} [NormedCommRing B] [NormedAlgebra ℂ_[p] B] [Algebra (PadicAlgCl p) B] [MulSemiringAction P B]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] B] [SMulCommClass P ℂ_[p] B] (T : EquivariantTheory (P := P) ℂ_[p] B (Y.toCover hP.1 pencil))
include T

theorem mem_sup (tate : AxSenTate p) (hβ : IsCharacter M.toSubgroup β) : β ∈ weightZero (localAut Y) M.toSubgroup ⊔
    span ℂ_[p] {b | IsSemiInvariant (localAut Y) M.toSubgroup (fun σ => (cyclotomicValue σ)⁻¹) b} := by
  classical
  have kernel {β} := T.hasRatio_zero_iff (isLocalAction Y) M (β := β)
  obtain ⟨y, -, eq⟩ := T.exists_basis M
  choose b hb using fun i => eq.ge (subset_span ⟨i, rfl⟩)
  obtain ⟨w, -, -, hw⟩ := T.exists_ratio M β hβ
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℂ_[p]).1 (eq.le ⟨β, hw⟩)
  rw [← sub_add_cancel β (∑ i, c i • b i)]
  refine add_mem (mem_sup_left (kernel.1 (by simpa using hw.sub (.sum .univ hb c)))) (sum_mem fun i _ => smul_mem _ _ ?_)
  refine (exists_weight_one Y hP tate (hb i).1 ?_).elim fun a h =>
    Submodule.mem_sup.2 ⟨a, h.1, _, subset_span h.2, add_sub_cancel ..⟩
  filter_upwards [isCharacter_translate Y (hb i).1, (isLocalAction Y).2 {algebraMap Y.F Y.E t, algebraMap Y.F Y.E (t / r), y i}]
    with σ character ⟨α, e, lifts⟩
  obtain ⟨w, -, -, hw⟩ := T.exists_ratio M _ character
  have := T.equivariant (I := {i}) (c := 1) (y := y) (β := b i) (by simpa using hb i) hw lifts
    ⟨Finset.mem_insert_self .., Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩ (by simp) (isExtension_act σ)
    fun γ _ _ => e ▸ translate_apply Y σ γ
  rw [Finset.sum_singleton, Pi.one_apply, map_one, one_smul] at this
  exact kernel.1 (sub_eq_zero.2 this.symm ▸ (hw.smul (cyclotomicValue σ)).sub (hb i))

theorem exists_mem (hg : 3 ≤ g) (hψ : IsOpen (ψ.ker : Set P)) (ne : ψ ≠ 1) :
    ∃ β ∈ weightZero (localAut Y) ψ.ker, IsEigenclass ψ β ∧ ∃ y ∈ ψ.ker, β y ≠ 0 := by
  obtain ⟨f, independent⟩ := exists_linearIndependent_of_le_finrank (hP.finrank_cohomology hψ ne).ge
  obtain ⟨c, ⟨i, hi⟩, zero⟩ := T.exists_kernel hψ (β := fun i γ => (f i).1 γ • 1) (by rw [Y.genus_eq hP]; omega)
    (fun i => ⟨((f i).2.1.1.smul continuous_const).continuousOn, fun a ha b hb => by rw [(f i).2.1.2.2 a ha b hb, add_smul]⟩)
    fun i a γ _ => by rw [(f i).2.2, mul_smul]
  refine ⟨_, (T.hasRatio_zero_iff (isLocalAction Y) ⟨⟨ψ.ker, hψ⟩, ψ.normal_ker⟩).1 zero,
    fun a γ _ => by simp [(f _).2.2, mul_smul, Finset.smul_sum], ?_⟩
  contrapose! hi
  refine (forall_dual_apply_eq_zero_iff (PadicAlgCl p) _).1 fun l =>
    Fintype.linearIndependent_iff.1 independent (l ∘ c) (Subtype.ext (funext fun γ => ?_)) i
  by_cases hγ : γ ∈ ψ.ker
  · simpa [mul_comm (l _)] using congrArg l (hi γ hγ)
  · simp [(f _).2.1.2.1 γ hγ]

theorem exists_notMem [NormOneClass B] (hg : 2 ≤ g) (hψ : IsOpen (ψ.ker : Set P)) :
    ∃ β ∉ weightZero (localAut Y) ψ.ker, IsCharacter ψ.ker β ∧ IsEigenclass ψ β := by
  let M : OpenNormalSubgroup P := ⟨⟨ψ.ker, hψ⟩, ψ.normal_ker⟩
  have := ψ.ker.quotient_finite_of_isOpen hψ
  have := Fintype.ofFinite (P ⧸ ψ.ker)
  have := NormOneClass.nontrivial (G := B)
  obtain ⟨y, mem, y0, eigen⟩ := exists_eigenform Y hP pencil hg hψ
  obtain ⟨b, hb⟩ := T.surjective M y mem
  have ratio := HasRatio.sum .univ (fun a : P ⧸ ψ.ker => hb.conj T.isCharacter a.out)
    fun a => algebraMap (PadicAlgCl p) ℂ_[p] (ψ a.out)
  simp only [algebraMap_smul, ← T.j_smul, ← map_smul T.j (_ : PadicAlgCl p), eigen, ← map_sum] at ratio
  refine ⟨_, fun zero => ?_, ratio.1, fun a γ hγ => ?_⟩
  · simpa [y0] using (map_eq_zero T.j).1 (ratio.unique (T.tate M) ((T.hasRatio_zero_iff (isLocalAction Y) M).2 zero))
  have inner (a δ) (hδ : δ ∈ ψ.ker) : b ((a * δ)⁻¹ * γ * (a * δ)) = b (a⁻¹ * γ * a) := by
    have conj := ψ.normal_ker.conj_mem' γ hγ a
    rw [show (a * δ)⁻¹ * γ * (a * δ) = δ⁻¹ * (a⁻¹ * γ * a * δ) by group, hb.1.2 _ (inv_mem hδ) _ (mul_mem conj hδ),
      hb.1.2 _ conj _ hδ, hb.1.map_inv hδ]
    ring
  simpa [mul_assoc] using sum_twist ψ (fun a => b (a⁻¹ * γ * a)) inner a

end HodgeTate

theorem hasHodgeTateDecomposition [RiemannExistence] (tate : AxSenTate p) {P : Type} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] (hP : IsProSurfaceGroup p g P)
    (Y : Curve p (PadicAlgCl p) P) (hg : 3 ≤ g) : HasHodgeTateDecomposition₂ Y := by
  obtain ⟨_, _, pencil⟩ := Y.exists_isCanonicalPencil (by omega) hP
  obtain ⟨B, _, _, _, _, _, _, _, _, _, _, ⟨T⟩⟩ :=
    exists_equivariantTheory (Y.toCover hP.1 pencil) (Genus.isTateField_padicAlgCl p)
  exact ⟨fun _ _ => HodgeTate.mem_sup (P := .of P) (Y := Y) (hP := hP) T tate,
    HodgeTate.exists_mem (P := .of P) (Y := Y) (hP := hP) T hg,
    fun hψ _ => HodgeTate.exists_notMem (P := .of P) (Y := Y) (hP := hP) T (by omega) hψ⟩

end MainClauses.AnabelianReciprocity.ProP.Two
