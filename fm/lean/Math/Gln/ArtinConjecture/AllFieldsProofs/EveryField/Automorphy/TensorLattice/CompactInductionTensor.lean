import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.TensorLattice.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFieldsProofs.EfAuto.S1OffLatP
open CategoryTheory MonoidalCategory ArtinAllFields.EF ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Cx.Lc Function Topology

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

section parts
variable {T₁ T₂ : Set (Pl K)}

theorem part_union_part_union (a : GA K N) : part (T₁ ∪ T₂) (part (T₁ ∪ T₂) a) = part (T₁ ∪ T₂) a :=
  ga_ext fun v => by by_cases h : v ∈ T₁ ∪ T₂ <;> simp [h]

theorem pt_u1 (a : GA K N) : part T₁ (part (T₁ ∪ T₂) a) = part T₁ a :=
  ga_ext fun v => by by_cases h1 : v ∈ T₁ <;> by_cases h2 : v ∈ T₂ <;> simp [h1, h2]

theorem pt_u2 (a : GA K N) : part T₂ (part (T₁ ∪ T₂) a) = part T₂ a :=
  ga_ext fun v => by by_cases h1 : v ∈ T₁ <;> by_cases h2 : v ∈ T₂ <;> simp [h1, h2]

theorem pt_compl (T : Set (Pl K)) (b : GA K N) : part T (part Tᶜ b) = 1 :=
  ga_ext fun v => by by_cases h : v ∈ T <;> simp [h]

theorem pt_k1 (dis : Disjoint T₁ T₂) (x y : GA K N) : part T₁ (part T₁ x * part T₂ y) = part T₁ x :=
  ga_ext fun v => by
    by_cases h1 : v ∈ T₁
    · have h2 : v ∉ T₂ := Set.disjoint_left.1 dis h1
      simp [h1, h2]
    · simp [h1]

theorem pt_k2 (dis : Disjoint T₁ T₂) (x y : GA K N) : part T₂ (part T₁ x * part T₂ y) = part T₂ y :=
  ga_ext fun v => by
    by_cases h2 : v ∈ T₂
    · have h1 : v ∉ T₁ := fun h => Set.disjoint_left.1 dis h h2
      simp [h1, h2]
    · simp [h2]

theorem pt_c1 (dis : Disjoint T₁ T₂) (g x y : GA K N) : part T₁ (g⁻¹ * (part T₁ (g * x) * part T₂ (g * y))) = part T₁ x :=
  ga_ext fun v => by
    by_cases h1 : v ∈ T₁
    · have h2 : v ∉ T₂ := Set.disjoint_left.1 dis h1
      simp [h1, h2]
    · simp [h1]

theorem pt_c2 (dis : Disjoint T₁ T₂) (g x y : GA K N) : part T₂ (g⁻¹ * (part T₁ (g * x) * part T₂ (g * y))) = part T₂ y :=
  ga_ext fun v => by
    by_cases h2 : v ∈ T₂
    · have h1 : v ∉ T₁ := fun h => Set.disjoint_left.1 dis h h2
      simp [h1, h2]
    · simp [h2]

theorem mem_pre_grp {J₁ J₂ : Subgroup (GA K N)} (a : GA K N) :
    a ∈ (grp T₁ T₂ J₁ J₂).comap (part (T₁ ∪ T₂)) ↔ part T₁ a ∈ J₁ ∧ part T₂ a ∈ J₂ := by
  rw [Subgroup.mem_comap, mem_grp, part_union_part_union, pt_u1, pt_u2]; exact and_iff_right rfl
end parts

section sum
variable {T : Set (Pl K)} {J : Subgroup (GA K N)}

theorem exists_compl (T : Set (Pl K)) (J : Subgroup (GA K N)) :
    ∃ C : Set (GA K N), Bijective fun c : C => ((c : GA K N) : GA K N ⧸ J.comap (part T)) := by
  obtain ⟨C, bij, -⟩ := (J.comap (part T)).exists_isComplement_left 1
  rw [Subgroup.isComplement_subgroup_right_iff_bijective] at bij
  exact ⟨C, bij⟩

theorem sum_of (op : IsOpen (part T ⁻¹' (J : Set (GA K N)))) {I : Type} (κ : I → GA K N)
    (bij : Bijective fun i => ((κ i : GA K N) : GA K N ⧸ J.comap (part T)))
    {R : Type} [CommRing R] (W : Rep.{0} R J) (sm : IsSmoothRep W) :
    ∃ e : (compactInductionFunctor R T J).obj W ≃ₗ[R] I →₀ W, ∀ f i, e f i = f.1 (κ i) := by
  have op' : IsOpen ((J.comap (part T) : Subgroup (GA K N)) : Set (GA K N)) := op
  let π : J.comap (part T) →ₜ* J :=
    ⟨(part T).subgroupComap J, ((continuous_part T).comp continuous_subtype_val).subtype_mk _⟩
  have hπ : ∀ a (j : J), part T a = j ↔ ∃ m, π ⟨a, m⟩ = j :=
    fun a j => ⟨fun e => ⟨show part T a ∈ J from e ▸ j.2, Subtype.ext e⟩, fun e => congrArg Subtype.val e.2⟩
  have := QuotientGroup.discreteTopology op'
  have fin (f : (compactInductionFunctor R T J).obj W) : (support fun i : I => f.1 (κ i)).Finite := by
    obtain ⟨D, k, z⟩ := f.2.2.2
    exact ((k.image (QuotientGroup.continuous_mk (N := J.comap (part T)))).finite_of_discrete.preimage bij.1.injOn).subset fun c =>
      not_imp_comm.1 fun n => z (κ c) fun b m d => n ⟨_, d, QuotientGroup.mk_mul_of_mem _ ((hπ ..).1 m.1).1⟩
  let e : (compactInductionFunctor R T J).obj W →ₗ[R] I →₀ W :=
    ⟨⟨fun f => .ofSupportFinite _ (fin f), fun _ _ => Finsupp.ext fun _ => rfl⟩, fun _ _ => Finsupp.ext fun _ => rfl⟩
  refine ⟨.ofBijective e ⟨(injective_iff_map_eq_zero e).2 fun f z => Subtype.ext (funext fun a => ?_), fun x => ?_⟩, fun _ _ => rfl⟩
  · obtain ⟨c, k⟩ := bij.2 a
    have := f.2.1 (a⁻¹ * κ c, π ⟨_, QuotientGroup.eq.1 k.symm⟩, 1) ⟨(hπ ..).2 ⟨QuotientGroup.eq.1 k.symm, rfl⟩, rfl⟩ a
    simpa [show f.1 (κ c) = 0 from congr($z c)] using this.symm
  refine Finsupp.induction_linear (motive := (· ∈ LinearMap.range e)) x (zero_mem _) (fun _ _ => add_mem) fun c w => ?_
  obtain ⟨F, ins, off⟩ : ∃ F : GA K N → W, (∀ l : J.comap (part T), F l = W.ρ (π l) w) ∧ ∀ a ∉ J.comap (part T), F a = 0 :=
    ⟨fun a => if m : a ∈ J.comap (part T) then W.ρ (π ⟨a, m⟩) w else 0, fun l => dif_pos l.2, fun _ n => dif_neg n⟩
  have left (l : J.comap (part T)) (a) : F (l * a) = W.ρ (π l) (F a) := by
    by_cases m : a ∈ J.comap (part T)
    · lift a to J.comap (part T) using m; rw [← Subgroup.coe_mul, ins, ins]; simp
    · rw [off a m, off _ (by rwa [(J.comap (part T)).mul_mem_cancel_left l.2]), map_zero]
  have right : ∀ᶠ x in 𝓝 1, ∀ a, F (a * x) = F a := by
    refine (op'.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : J.comap (part T))).ge (Filter.mem_map.2 ?_)
    filter_upwards [((map_continuous π).tendsto' 1 1 (map_one π)).eventually (sm w)] with (l : J.comap (part T)) e a
    by_cases m : a ∈ J.comap (part T)
    · lift a to J.comap (part T) using m; rw [left, ins, e, ins]
    · rw [off a m, off _ (by rwa [(J.comap (part T)).mul_mem_cancel_right l.2])]
  refine ⟨⟨fun a => F (a⁻¹ * κ c), ?_, ?_, {κ c}, isCompact_singleton,
      fun a n => off _ fun m => n (_, π ⟨_, m⟩, 1) ⟨(hπ ..).2 ⟨m, rfl⟩, rfl⟩ (by simp)⟩,
    Finsupp.ext fun d => show F ((κ d)⁻¹ * κ c) = _ from ?_⟩
  · rintro ⟨l, j, r⟩ ⟨e, rfl : r = 1⟩ a
    obtain ⟨m, rfl⟩ := (hπ l j).1 e
    simp [← left, mul_assoc]
  · exact (((Par.conj_nhds (κ c)⁻¹).comp (continuous_inv.tendsto' 1 1 inv_one)).eventually right).mono
      fun x e a => by simpa [mul_assoc] using e (a⁻¹ * κ c)
  · rcases eq_or_ne d c with rfl | ne
    · simpa [ins 1] using ins 1
    · rw [Finsupp.single_eq_of_ne ne]; exact off _ fun m => ne (bij.1 (QuotientGroup.eq.2 m))
end sum

section tensor
variable {T₁ T₂ : Set (Pl K)} {J₁ J₂ : Subgroup (GA K N)} {R : Type} [CommRing R]

theorem tendsto_p₁ : Filter.Tendsto (p₁ (T₁ := T₁) (T₂ := T₂) (J₁ := J₁) (J₂ := J₂)) (𝓝 1) (𝓝 1) := by
  have c : Continuous (p₁ (T₁ := T₁) (T₂ := T₂) (J₁ := J₁) (J₂ := J₂)) :=
    ((continuous_part T₁).comp continuous_subtype_val).subtype_mk _
  exact c.tendsto' 1 1 (MonoidHom.map_one _)

theorem tendsto_p₂ : Filter.Tendsto (p₂ (T₁ := T₁) (T₂ := T₂) (J₁ := J₁) (J₂ := J₂)) (𝓝 1) (𝓝 1) := by
  have c : Continuous (p₂ (T₁ := T₁) (T₂ := T₂) (J₁ := J₁) (J₂ := J₂)) :=
    ((continuous_part T₂).comp continuous_subtype_val).subtype_mk _
  exact c.tendsto' 1 1 (MonoidHom.map_one _)

theorem isSmooth_tensor_of_isSmooth {W₁ : Rep.{0} R J₁} {W₂ : Rep.{0} R J₂} (sm₁ : IsSmoothRep W₁) (sm₂ : IsSmoothRep W₂) :
    IsSmoothRep (tens (T₁ := T₁) (T₂ := T₂) W₁ W₂) := fun z => by
  induction z using TensorProduct.induction_on with
  | zero => exact Filter.Eventually.of_forall fun g => map_zero _
  | tmul x y =>
    filter_upwards [tendsto_p₁.eventually (sm₁ x), tendsto_p₂.eventually (sm₂ y)] with g a b
    rw [tens_ρ, a, b]
  | add x y hx hy =>
    filter_upwards [hx, hy] with g a b
    exact (LinearMap.map_add _ x y).trans (congrArg₂ (· + ·) a b)

theorem mem_tens (dis : Disjoint T₁ T₂) {W₁ : Rep.{0} R J₁} {W₂ : Rep.{0} R J₂}
    (f₁ : (compactInductionFunctor R T₁ J₁).obj W₁) (f₂ : (compactInductionFunctor R T₂ J₂).obj W₂) :
    (fun a => f₁.1 a ⊗ₜ[R] f₂.1 a) ∈
      indSub {b : GA K N × grp T₁ T₂ J₁ J₂ × R | part (T₁ ∪ T₂) b.1 = b.2.1 ∧ b.2.2 = 1} (tens W₁ W₂) := by
  obtain ⟨a₁, s₁, C₁, k₁, z₁⟩ := f₁.2
  obtain ⟨a₂, s₂, C₂, k₂, z₂⟩ := f₂.2
  refine ⟨fun b hb g => ?_, (s₁.and s₂).mono fun x h g => ?_, part T₁ '' C₁ * part T₂ '' C₂,
    (k₁.image (continuous_part T₁)).mul (k₂.image (continuous_part T₂)), fun g hg => ?_⟩
  · obtain ⟨e, hr⟩ := hb
    have e₁ : part T₁ b.1 = ((p₁ b.2.1 : J₁) : GA K N) := by rw [coe_p₁, ← e, pt_u1]
    have e₂ : part T₂ b.1 = ((p₂ b.2.1 : J₂) : GA K N) := by rw [coe_p₂, ← e, pt_u2]
    have h1 := a₁ (b.1, p₁ b.2.1, 1) ⟨e₁, rfl⟩ g
    have h2 := a₂ (b.1, p₂ b.2.1, 1) ⟨e₂, rfl⟩ g
    simp only [one_smul] at h1 h2
    rw [hr, one_smul]
    exact congrArg₂ (· ⊗ₜ[R] ·) h1 h2
  · show f₁.1 (x * g) ⊗ₜ[R] f₂.1 (x * g) = f₁.1 g ⊗ₜ[R] f₂.1 g
    rw [h.1 g, h.2 g]
  · show f₁.1 g ⊗ₜ[R] f₂.1 g = 0
    by_cases n₁ : f₁.1 g = 0
    · rw [n₁, TensorProduct.zero_tmul]
    by_cases n₂ : f₂.1 g = 0
    · rw [n₂, TensorProduct.tmul_zero]
    obtain ⟨b₁, m₁, c₁⟩ : ∃ b ∈ {b : GA K N × J₁ × R | part T₁ b.1 = b.2.1 ∧ b.2.2 = 1}, g * b.1 ∈ C₁ := by
      by_contra h; exact n₁ (z₁ g fun b m hm => h ⟨b, m, hm⟩)
    obtain ⟨b₂, m₂, c₂⟩ : ∃ b ∈ {b : GA K N × J₂ × R | part T₂ b.1 = b.2.1 ∧ b.2.2 = 1}, g * b.1 ∈ C₂ := by
      by_contra h; exact n₂ (z₂ g fun b m hm => h ⟨b, m, hm⟩)
    exfalso
    set c := g⁻¹ * (part T₁ (g * b₁.1) * part T₂ (g * b₂.1)) with hc
    have mc : part (T₁ ∪ T₂) c ∈ grp T₁ T₂ J₁ J₂ := by
      refine ⟨part_union_part_union c, ?_, ?_⟩
      · rw [pt_u1, hc, pt_c1 dis, m₁.1]; exact b₁.2.1.2
      · rw [pt_u2, hc, pt_c2 dis, m₂.1]; exact b₂.2.1.2
    refine hg (c, ⟨_, mc⟩, 1) ⟨rfl, rfl⟩ ?_
    show g * c ∈ _
    rw [hc, mul_inv_cancel_left]
    exact Set.mul_mem_mul ⟨_, c₁, rfl⟩ ⟨_, c₂, rfl⟩
end tensor

section main
variable {T₁ T₂ : Set (Pl K)} {J₁ J₂ : Subgroup (GA K N)} {R : Type} [CommRing R]

theorem mem_grp_part (a : GA K N) :
    part (T₁ ∪ T₂) a ∈ grp T₁ T₂ J₁ J₂ ↔ part T₁ a ∈ J₁ ∧ part T₂ a ∈ J₂ := by
  rw [mem_grp, part_union_part_union, pt_u1, pt_u2]; exact and_iff_right rfl

theorem bij_pair (dis : Disjoint T₁ T₂) {C₁ C₂ : Set (GA K N)}
    (b₁ : Bijective fun c : C₁ => ((c : GA K N) : GA K N ⧸ J₁.comap (part T₁)))
    (b₂ : Bijective fun c : C₂ => ((c : GA K N) : GA K N ⧸ J₂.comap (part T₂))) :
    Bijective fun c : C₁ × C₂ =>
      ((part T₁ (c.1 : GA K N) * part T₂ (c.2 : GA K N) : GA K N) : GA K N ⧸ (grp T₁ T₂ J₁ J₂).comap (part (T₁ ∪ T₂))) := by
  refine ⟨fun c d h => ?_, fun a => ?_⟩
  · have h' := (mem_grp_part (T₁ := T₁) (T₂ := T₂) (J₁ := J₁) (J₂ := J₂) _).1 (QuotientGroup.eq.1 h)
    simp only [map_mul, map_inv, pt_k1 dis, pt_k2 dis] at h'
    have e₁ : c.1 = d.1 := b₁.1 (QuotientGroup.eq.2
      (show part T₁ ((c.1 : GA K N)⁻¹ * (d.1 : GA K N)) ∈ J₁ by simpa only [map_mul, map_inv] using h'.1))
    have e₂ : c.2 = d.2 := b₂.1 (QuotientGroup.eq.2
      (show part T₂ ((c.2 : GA K N)⁻¹ * (d.2 : GA K N)) ∈ J₂ by simpa only [map_mul, map_inv] using h'.2))
    exact Prod.ext e₁ e₂
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨c₁, k₁⟩ := b₁.2 (a : GA K N ⧸ J₁.comap (part T₁))
    obtain ⟨c₂, k₂⟩ := b₂.2 (a : GA K N ⧸ J₂.comap (part T₂))
    refine ⟨(c₁, c₂), QuotientGroup.eq.2 ((mem_grp_part (T₁ := T₁) (T₂ := T₂) (J₁ := J₁) (J₂ := J₂) _).2 ⟨?_, ?_⟩)⟩
    · have := QuotientGroup.eq.1 k₁
      rw [map_mul, map_inv, pt_k1 dis]
      simpa only [Subgroup.mem_comap, map_mul, map_inv] using this
    · have := QuotientGroup.eq.1 k₂
      rw [map_mul, map_inv, pt_k2 dis]
      simpa only [Subgroup.mem_comap, map_mul, map_inv] using this

theorem isOpen_pre_grp (h₁ : IsCompactOpenSubgroupAt T₁ J₁) (h₂ : IsCompactOpenSubgroupAt T₂ J₂) :
    IsOpen (part (T₁ ∪ T₂) ⁻¹' ((grp T₁ T₂ J₁ J₂ : Subgroup (GA K N)) : Set (GA K N))) := by
  have e : part (T₁ ∪ T₂) ⁻¹' ((grp T₁ T₂ J₁ J₂ : Subgroup (GA K N)) : Set (GA K N)) =
      part T₁ ⁻¹' (J₁ : Set (GA K N)) ∩ part T₂ ⁻¹' (J₂ : Set (GA K N)) := by
    ext a
    exact mem_grp_part (T₁ := T₁) (T₂ := T₂) (J₁ := J₁) (J₂ := J₂) a
  rw [e]; exact h₁.isOpen.inter h₂.isOpen

theorem compactInd_apply_part {T : Set (Pl K)} {J : Subgroup (GA K N)} {W : Rep.{0} R J} (f : (compactInductionFunctor R T J).obj W) (a : GA K N) :
    f.1 (part T a) = f.1 a :=
  Par.apply_part (T := T) (𝔅 := {b : GA K N × J × R | part T b.1 = b.2.1 ∧ b.2.2 = 1})
    (fun b => ⟨by rw [pt_compl]; rfl, rfl⟩) f.2 a

def tensEquiv (W₁ : Rep.{0} R J₁) (W₂ : Rep.{0} R J₂) : (W₁ ⊗[R] W₂) ≃ₗ[R] (tens (T₁ := T₁) (T₂ := T₂) W₁ W₂) :=
  LinearEquiv.refl R _

theorem compactInduction_tensor_iso (dis : Disjoint T₁ T₂) (h₁ : IsCompactOpenSubgroupAt T₁ J₁) (h₂ : IsCompactOpenSubgroupAt T₂ J₂) (W₁ : Rep.{0} R J₁) (W₂ : Rep.{0} R J₂)
    (sm₁ : IsSmoothRep W₁) (sm₂ : IsSmoothRep W₂) :
    Nonempty ((compactInductionFunctor R T₁ J₁).obj W₁ ⊗ (compactInductionFunctor R T₂ J₂).obj W₂ ≅ (compactInductionFunctor R (T₁ ∪ T₂) (grp T₁ T₂ J₁ J₂)).obj (tens W₁ W₂)) := by
  obtain ⟨C₁, b₁⟩ := exists_compl T₁ J₁
  obtain ⟨C₂, b₂⟩ := exists_compl T₂ J₂
  obtain ⟨e₁, he₁⟩ := sum_of h₁.isOpen Subtype.val b₁ W₁ sm₁
  obtain ⟨e₂, he₂⟩ := sum_of h₂.isOpen Subtype.val b₂ W₂ sm₂
  obtain ⟨e, he⟩ := sum_of (isOpen_pre_grp h₁ h₂) _ (bij_pair dis b₁ b₂) (tens W₁ W₂) (isSmooth_tensor_of_isSmooth sm₁ sm₂)
  let X : Rep.{0} R (GA K N) := (compactInductionFunctor R T₁ J₁).obj W₁ ⊗ (compactInductionFunctor R T₂ J₂).obj W₂
  let Y : Rep.{0} R (GA K N) := (compactInductionFunctor R (T₁ ∪ T₂) (grp T₁ T₂ J₁ J₂)).obj (tens W₁ W₂)
  let E : X ≃ₗ[R] Y := TensorProduct.congr e₁ e₂ ≪≫ₗ finsuppTensorFinsupp R R W₁ W₂ C₁ C₂ ≪≫ₗ
    Finsupp.mapRange.linearEquiv (tensEquiv W₁ W₂) ≪≫ₗ e.symm
  have key (f₁ : (compactInductionFunctor R T₁ J₁).obj W₁) (f₂ : (compactInductionFunctor R T₂ J₂).obj W₂) :
      (E (f₁ ⊗ₜ[R] f₂)).1 = fun a => f₁.1 a ⊗ₜ[R] f₂.1 a := by
    have : E (f₁ ⊗ₜ[R] f₂) = ⟨_, mem_tens dis f₁ f₂⟩ := e.injective (by
      ext ⟨c₁, c₂⟩
      simp only [E, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
        Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply, he]
      change tensEquiv W₁ W₂ ((finsuppTensorFinsupp R R W₁ W₂ C₁ C₂) (e₁ f₁ ⊗ₜ[R] e₂ f₂) (c₁, c₂)) = _
      rw [finsuppTensorFinsupp_apply, he₁, he₂]
      show f₁.1 c₁ ⊗ₜ[R] f₂.1 c₂ = f₁.1 (part T₁ c₁.1 * part T₂ c₂.1) ⊗ₜ[R] f₂.1 (part T₁ c₁.1 * part T₂ c₂.1)
      rw [← compactInd_apply_part f₁ (part T₁ c₁.1 * part T₂ c₂.1), ← compactInd_apply_part f₂ (part T₁ c₁.1 * part T₂ c₂.1),
        pt_k1 dis, pt_k2 dis, compactInd_apply_part, compactInd_apply_part])
    rw [this]
  have eqv (g : GA K N) (v : X) : E (X.ρ g v) = Y.ρ g (E v) := by
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul f₁ f₂ =>
      have h1 : X.ρ g (f₁ ⊗ₜ[R] f₂) =
          ((compactInductionFunctor R T₁ J₁).obj W₁).ρ g f₁ ⊗ₜ[R] ((compactInductionFunctor R T₂ J₂).obj W₂).ρ g f₂ := rfl
      rw [h1]
      refine Subtype.ext (funext fun a => ?_)
      rw [key]
      show _ = (E (f₁ ⊗ₜ[R] f₂)).1 (g⁻¹ * a)
      rw [key]; rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨i, -⟩ := Par.exists_iso E.toLinearMap E.bijective eqv
  exact ⟨i⟩
end main

end ArtinAllFieldsProofs.EfAuto.S1OffLatP
