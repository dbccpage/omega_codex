import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.LinesDual
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
noncomputable section
namespace ArtinAllFields.EF.MC.Annihilation
open ArtinSoluble Lines Tate Selmer Module MatRep Matrix
open ArtinSoluble.C.Gal.LineConditions (τ_loc φ_loc toK_inK)
variable {p : ℕ} [Fact p.Prime] {A κ ι σ : Type} [CommRing A] [Field κ] [Algebra A κ] [Fintype ι] [DecidableEq ι] {K : LimitField p}
  {S T : Set (Place p)} {Q : σ → Marked p} {ρ : MatRep K.toSubgroup ι κ} {q : Marked p} {W W' : Submodule κ (K.toSubgroup → ι → κ)}

theorem exists_slope {V V' : Type} [AddCommGroup V] [Module κ V] [AddCommGroup V'] [Module κ V'] (U : Submodule κ V) [FiniteDimensional κ U]
    (s f : V →ₗ[κ] V') {θ : ℕ → κ} (hθ : θ.Injective) :
    ∃ m, ∀ N ≤ U, (∀ x ∈ N, s x = θ m • f x) → finrank κ N ≤ finrank κ ↥(U ⊓ LinearMap.ker s) := by
  obtain ⟨g, hg⟩ : ∃ g : V' →ₗ[κ] U, ∀ x ∈ U, s (g (s x)) = s x := by
    obtain ⟨g, hg⟩ := (s ∘ₗ U.subtype).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
    obtain ⟨g, rfl⟩ := g.exists_extend
    exact ⟨g, fun x hx => congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, ⟨x, hx⟩, rfl⟩)⟩
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (Set.infinite_range_of_injective (inv_injective.comp hθ)).exists_notMem_finite
    (End.finite_hasEigenvalue (g ∘ₗ f ∘ₗ U.subtype))
  refine ⟨m, fun N le h => LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.id - U.subtype ∘ₗ g ∘ₗ s).restrict fun x hx =>
    ⟨U.sub_mem (le hx) (g _).2, by simp [hg x (le hx)]⟩) ((injective_iff_map_eq_zero _).2 fun x e => by_contra fun ne => hm ?_)⟩
  have e : (⟨x, le x.2⟩ : U) = g (s x) := Subtype.ext (sub_eq_zero.1 (congrArg Subtype.val e))
  have ne : (⟨x, le x.2⟩ : U) ≠ 0 := by simpa using ne
  rw [h x x.2, map_smul] at e
  exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 ((eq_inv_smul_iff₀ (left_ne_zero_of_smul (e ▸ ne))).2 e.symm), ne⟩

theorem finrank_cobd_le {G : Type} [Group G] (ρ : MatRep G ι κ) : finrank κ (LinearMap.range (cobd ρ.lin)) ≤ Fintype.card ι :=
  (LinearMap.finrank_range_le _).trans (by simp)

variable (A ρ) in
def Bal (S : Set (Place p)) (W : Submodule κ (K.toSubgroup → ι → κ)) : Prop := (∀ x, cobd ρ.lin x ∈ W) ∧
  ∃ (σ : Type) (_ : Fintype σ) (v : σ → Place p) (C : ∀ j, Submodule κ (ρ.localOneCocycles A (v j))), IsReps K S v ∧
    (∀ j, 2 * finrank κ (C j) ≤ (2 + Dual.pDeg K (v j)) * Fintype.card ι) ∧
    ∀ {J h} (hh : IsContCocycle A ρ.lin J h), h ∈ W ↔ ∀ j, ⟨Tate.loc (v j) h, loc_mem hh _⟩ ∈ C j

theorem Bal.union (a : Bal A ρ S W) (b : Bal A ρ T W') (hS : IsStable K S) (d : Disjoint S T) : Bal A ρ (S ∪ T) (W ⊓ W') := by
  obtain ⟨a₀, σ, _, v, C, a₁, a₂, a₃⟩ := a
  obtain ⟨b₀, τ, _, u, D, b₁, b₂, b₃⟩ := b
  exact ⟨fun x => ⟨a₀ x, b₀ x⟩, σ ⊕ τ, inferInstance, Sum.elim v u, Sum.rec C D, Aux.AuxiliaryPrimeExistence₃.reps_sum a₁ b₁ hS d, Sum.rec a₂ b₂,
    fun hh => ((a₃ hh).and (b₃ hh)).trans (by rw [Sum.forall]; rfl)⟩

variable (ι) in
def slope (H : Subgroup (𝔾 p)) (q : Marked p) (t : κ) : Submodule κ (H → ι → κ) :=
  LinearMap.eqLocus (LinearMap.proj (R := κ) (φ := fun _ => ι → κ) (inK H q.τ)) (t • LinearMap.proj (inK H q.φ))

theorem mem_slope {H} {t : κ} {h} : h ∈ slope ι H q t ↔ h (inK H q.τ) = t • h (inK H q.φ) := .rfl

variable [CA.IsCNL A]

theorem balanced_trivialOn (hS : IsPrimeSet K S) : Bal A ρ S (trivialOn ρ.lin S) := by
  obtain ⟨n, v, hv⟩ := hS.exists_reps
  refine ⟨fun x _ _ => ⟨x, fun _ _ => rfl⟩, _, inferInstance, v, fun j => (ρ.localOneCoboundaries (v j)).comap (Submodule.subtype _), hv,
    fun j => Nat.mul_le_mul (Nat.le_add_right ..) ?_, fun hh => mem_trivialOn_iff hh hv⟩
  rw [← Submodule.finrank_map_subtype_eq]
  exact (Submodule.finrank_mono (Submodule.map_comap_le _ _)).trans (finrank_cobd_le _)

theorem balanced_iInf_slope [Fintype σ] (hρ : ρ.IsRep A S) (hQ : IsNew K S Q) (one : ∀ i, ρ (inK K (Q i).φ) = 1) (t : σ → κ) :
    Bal A ρ (primes K Q) (⨅ i, slope ι K.toSubgroup (Q i) (t i)) := by
  refine ⟨fun x => by simp [mem_slope, one, hρ.unr _ (Bundle.τ_mem (hQ.deep _) (hQ.not_mem _))], σ, inferInstance, fun i => (Q i).w,
    fun i => (slope ι _ (Q i) (t i)).comap (Submodule.subtype _), Bundle.isReps_iUnion hQ.inj,
    fun i => Nat.mul_le_mul (Nat.le_add_right ..) ?_, fun hh => (Submodule.mem_iInf _).trans (forall_congr' fun i => ?_)⟩
  · have h := hQ.deep i
    refine le_of_le_of_eq (LinearMap.finrank_le_finrank_of_injective (f := LinearMap.proj (inK _ (Q i).φ) ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _)
      ((injective_iff_map_eq_zero _).2 ?_)) (finrank_fintype_fun_eq_card κ (η := ι))
    rintro ⟨x, hx⟩ (e : x.1 (inK _ (Q i).φ) = 0)
    have a : IsContCocycle A (ρ.loc (Q i).w).lin ∅ x.1 := x.2
    have e' : x.1 (inK _ (Q i).τ) = 0 := (mem_slope.1 hx).trans (smul_eq_zero_of_right _ e)
    refine Subtype.ext (Subtype.ext (funext fun g => ?_))
    have cl : IsClosed (a.zeros.map (Subgroup.subtype _) : Set (𝔾 p)) :=
      ((Q i).w.isClosed_D.inter K.isClosed).isClosedMap_subtype_val _ a.cont.isClosed_zero
    obtain ⟨g', h1, h2⟩ := h.toIsOver.D_le cl ⟨_, e', by rw [inK_of_mem (τ_loc h)]; rfl⟩ ⟨_, e, by rw [inK_of_mem (φ_loc h)]; rfl⟩ g.2
    exact Subtype.ext h2 ▸ h1
  · rw [mem_slope, ← toK_inK (τ_loc (hQ.deep i)), ← toK_inK (φ_loc (hQ.deep i))]; rfl

attribute [local irreducible] Tate.pair

theorem Bal.exists_dual (bal : Bal A ρ S W) (hK : TotallyComplex K.toSubgroup ∧ 2 ∣ K.toSubgroup.index) (lev : IsLevel K S) (rep : ρ.IsRep A S)
    (inj : Function.Injective (cobd ρ.lin)) (big : ¬ ρ.cocycles A S ⊓ W ≤ LinearMap.range (cobd ρ.lin)) :
    ∃ b ∈ (ρ.tate A).cocycles A S, b ∉ LinearMap.range (cobd (ρ.tate A).lin) ∧ ∀ o : Marked p, o.IsDeep K → o.w ∉ S → o.w.I ≤ K →
      ∀ h ∈ ρ.cocycles A (S ∪ o.w.prime K), h ∈ W → h (inK _ o.τ) ⬝ᵥ b (inK _ o.φ) = 0 := by
  classical
  obtain ⟨cob, σ, _, y, C, reps, cnt, mem⟩ := bal
  have fd : ∀ v, FiniteDimensional κ (ρ.localOneCocycles A v) := fun v => (rep.isTate v).finrank_contCocycles.1
  let L := Submodule.pi Set.univ C
  have bd := fun x => (mem (rep.cobd x)).1 (cob x)
  have pt := finrank_condition hK.1 lev reps rep L fun x hx j _ => by
    obtain ⟨a, ha⟩ := hx j
    exact (congrArg (· ∈ C j) (Subtype.ext ha)).mp (bd a _)
  have dL : finrank κ L ≤ (Fintype.card σ + K.toSubgroup.index / 2) * Fintype.card ι := by
    have e : finrank κ L = ∑ j, finrank κ (C j) := ArtinSoluble.C.Gal.LineConditions.finrank_subPi (V := fun j => ρ.localOneCocycles A (y j)) _
    have := Finset.sum_le_sum (s := .univ) fun j _ => cnt j
    rw [← Finset.mul_sum, ← e, ← Finset.sum_mul, Finset.sum_add_distrib, sum_pDeg_level lev reps] at this
    refine Nat.le_of_mul_le_mul_left (this.trans_eq ?_) two_pos
    rw [← mul_assoc, mul_add, Nat.mul_div_cancel' hK.2]; simp [mul_comm]
  have := finite_cocycles hK.1 lev rep
  have h1 := Submodule.finrank_map_le (Submodule.subtype _) (L.comap (locAll S A y ρ))
  have le : LinearMap.range (cobd ρ.lin) ≤ (L.comap (locAll S A y ρ)).map (Submodule.subtype _) :=
    fun _ ⟨x, e⟩ => ⟨⟨cobd ρ.lin x, rep.cobd x⟩, fun j _ => bd x _, e⟩
  have h2 : finrank κ (LinearMap.range (cobd ρ.lin)) = Fintype.card ι := (LinearMap.finrank_range_of_inj inj).trans (by simp)
  have h4 := Submodule.finrank_lt_finrank_of_lt (le.lt_of_not_ge fun k => big fun h hh => k ⟨⟨h, hh.1⟩, fun j _ => (mem hh.1).1 hh.2 j, rfl⟩)
  obtain ⟨_, ⟨b, hb, rfl⟩, ne⟩ := SetLike.not_le_iff_exists.1 fun k : ((L.map (pairAll rep y)).dualCoannihilator.comap
      (locAll S A y (ρ.tate A))).map (Submodule.subtype _) ≤ LinearMap.range (cobd (ρ.tate A).lin) => by
    have := (Submodule.finrank_mono k).trans (finrank_cobd_le _)
    rw [Submodule.finrank_map_subtype_eq] at this
    omega
  refine ⟨b.1, b.2, ne, fun o d ho unr h hh hW => ?_⟩
  have orth := (Submodule.mem_dualCoannihilator _).1 (Submodule.mem_comap.1 hb) _
    (Submodule.mem_map_of_mem (r := fun j => ⟨Tate.loc (y j) h, loc_mem hh _⟩) (p := L) fun j _ => (mem hh).1 hW j)
  rw [pairAll_apply] at orth
  have new : IsNew K S fun _ : Unit => o := ⟨fun _ => d, fun _ => ho, fun _ _ _ _ _ => rfl⟩
  have sum := sum_pair hK.1 (Bundle.level lev _) (ArtinSoluble.C.Gal.LineConditions.reps_new lev.stable reps new) (rep.mono Set.subset_union_left)
    (cocycles_mono (Set.union_subset_union_right _ (Set.iUnion_const _).ge) hh) (cocycles_mono Set.subset_union_left b.2)
  obtain ⟨F, hF⟩ : ∃ F : Place p → κ, ∀ w, pair A (Tate.loc w h) (Tate.loc w b.1) = F w := ⟨_, fun _ => rfl⟩
  have h1 : ∑ j, F (y j) = 0 := (Finset.sum_congr rfl fun j _ => (hF _).symm).trans orth
  simp only [hF] at sum
  replace sum : F o.w = 0 := by simpa [h1] using sum
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) rep.p_mem
  have := (rep.isTate o.w).pair_deep (loc_mem hh _) (loc_mem b.2 _) (τ := ⟨_, τ_loc d⟩) (φ := ⟨_, φ_loc d⟩) d unr ψ
  have un : toK ⟨_, τ_loc d⟩ ∈ inertiaOff K.toSubgroup S := ⟨o.w, ho, d.isTau.1.1⟩
  rw [hF, sum, smul_zero] at this
  rw [this, ← toK_inK (τ_loc d), ← toK_inK (φ_loc d), inK_of_mem (τ_loc d), inK_of_mem (φ_loc d), tensor_apply,
    show (ρ.tate A).loc o.w ⟨_, τ_loc d⟩ = 1 from (rep.tate lev.2).unr _ un]
  simp [md_eq_dotProduct, Tate.loc, IsContCocycle.unr b.2 _ un]

theorem sah_lemma₃ {J h} (hh : IsContCocycle A ρ.lin J h) {z} {l : κ} (hz : ρ z = l • 1) (ne : l ≠ 1) (H : ∀ g, h ((g * z)⁻¹ * (z * g)) = 0) :
    h ∈ LinearMap.range (cobd ρ.lin) := by
  refine (Submodule.smul_mem_iff _ (sub_ne_zero.2 ne)).1 ⟨h z, funext fun g => ?_⟩
  have := hh.mul (g * z) ((g * z)⁻¹ * (z * g))
  rw [H, mul_inv_cancel_left, map_zero, hh.mul, hh.mul, lin_apply, hz, smul_mulVec, one_mulVec] at this
  rw [cobd_apply, Pi.smul_apply]
  linear_combination (norm := module) -this

variable {z : K.toSubgroup} {l : κˣ} (hz : ρ z = l.1 • 1) (hε : eps p z = 1) (hl : l ^ 2 ≠ 1) (irr : Submodule.span κ (Set.range ρ) = ⊤)
include hz hε hl irr

theorem exists_pair {J h b} (hh : IsContCocycle A ρ.lin J h) (hb : IsContCocycle A (ρ.tate A).lin J b)
    (nh : h ∉ LinearMap.range (cobd ρ.lin)) (nb : b ∉ LinearMap.range (cobd (ρ.tate A).lin)) :
    ∃ g, (ρ g = 1 ∧ eps p g = 1) ∧ h g ⬝ᵥ b g ≠ 0 := by
  have tate : ∀ (g : K.toSubgroup) (l : κˣ), ρ g = l.1 • 1 → eps p g = 1 → ρ.tate A g = l.1⁻¹ • 1 := fun g l a e => by
    have : ρ g⁻¹ = l.1⁻¹ • 1 := (eq_inv_smul_iff₀ l.ne_zero).2 (by rw [← smul_one_mul, ← a, ← map_mul, mul_inv_cancel, map_one])
    simp [tate_apply, epsChar_eq_one e, this]
  have one : ∀ {g}, ρ g = 1 ∧ eps p g = 1 → ρ.tate A g = 1 := fun {g} a => by simpa using tate g 1 (by simpa using a.1) a.2
  have comm : ∀ g, ρ ((g * z)⁻¹ * (z * g)) = 1 ∧ eps p ↑((g * z)⁻¹ * (z * g)) = 1 := fun g =>
    ⟨by rw [map_mul, show ρ (z * g) = ρ (g * z) by simp [hz], ← map_mul, inv_mul_cancel, map_one], by simp [hε]⟩
  have cj : ∀ g {x}, ρ x = 1 ∧ eps p x = 1 → ρ (g * x * g⁻¹) = 1 ∧ eps p ↑(g * x * g⁻¹) = 1 := fun g x a =>
    ⟨(MonoidHom.normal_ker ρ).conj_mem x a.1 g, by simp [a.2]⟩
  have l2 : l.1 ^ 2 ≠ 1 := fun e => hl (Units.ext e)
  have l1 : l.1 ≠ 1 := fun e => l2 (by rw [e, one_pow])
  by_contra! H
  have alt : ∀ {x y}, ρ x = 1 ∧ eps p x = 1 → ρ y = 1 ∧ eps p y = 1 → h y ⬝ᵥ b x + h x ⬝ᵥ b y = 0 := fun {x y} hx hy => by
    simpa [hh.mul, hb.mul, hx.1, one hx, H x hx, H y hy] using H (x * y) (by simp [hx, hy])
  have zero : ∀ {x y}, ρ x = 1 ∧ eps p x = 1 → ρ y = 1 ∧ eps p y = 1 → h x ⬝ᵥ b y = 0 := fun {x y} hx hy => by
    have := alt (cj z hx) hy
    rw [hh.conj z (by simp [hx.1]), hb.conj z (by simp [one hx]), lin_apply, lin_apply, hz, tate z l hz hε] at this
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul] at this
    exact mul_left_cancel₀ (sub_ne_zero.2 l2) (by linear_combination l.1 * this - alt hx hy - h y ⬝ᵥ b x * mul_inv_cancel₀ l.ne_zero)
  obtain ⟨x, hx, x0⟩ : ∃ x, (ρ x = 1 ∧ eps p x = 1) ∧ h x ≠ 0 := by by_contra! H; exact nh (sah_lemma₃ hh hz l1 fun g => H _ (comm g))
  suffices ∀ y, ρ y = 1 ∧ eps p y = 1 → b y = 0 from nb (sah_lemma₃ hb (tate z l hz hε) (inv_ne_one.2 l1) fun g => this _ (comm g))
  intro y hy
  have all : ∀ M ∈ Submodule.span κ (Set.range ρ), M *ᵥ h x ⬝ᵥ b y = 0 := fun M hM => by
    induction hM using Submodule.span_induction with
    | mem _ m => obtain ⟨g, rfl⟩ := m; rw [← lin_apply, ← hh.conj g (by simp [hx.1])]; exact zero (cj g hx) hy
    | zero => simp
    | add _ _ _ _ a b => simp [add_mulVec, a, b]
    | smul _ _ _ a => simp [smul_mulVec, a]
  obtain ⟨j, hj : h x j ≠ 0⟩ := Function.ne_iff.1 x0
  ext i
  simpa [single_mulVec, dotProduct, Function.update_apply, hj] using all (single i j 1) (irr.ge trivial)

variable (hK : TotallyComplex K.toSubgroup ∧ 2 ∣ K.toSubgroup.index) (lev : IsLevel K S) (rep : ρ.IsRep A S) {θ : ℕ → κ} (hθ : θ.Injective) (θ0 : ∀ m, θ m ≠ 0)
include hK lev rep hθ θ0

theorem Bal.step (bal : Bal A ρ S W) (big : ¬ ρ.cocycles A S ⊓ W ≤ LinearMap.range (cobd ρ.lin)) :
    ∃ (q : Marked p) (m : ℕ), q.IsDeep K ∧ (∀ x : 𝔾 p, x • q.w ∉ S) ∧ ρ (inK K q.φ) = 1 ∧
      ∀ N ≤ ρ.cocycles A (S ∪ q.w.prime K) ⊓ W, N ≤ slope ι _ q (θ m) → finrank κ N < finrank κ ↥(ρ.cocycles A S ⊓ W) := by
  obtain ⟨b, hb, nb, rcp⟩ := bal.exists_dual hK lev rep ((injective_iff_map_eq_zero _).2 fun x e => by
    have : (l.1 - 1) • x = 0 := by simpa only [cobd_apply, lin_apply, hz, smul_mulVec, one_mulVec, sub_smul, one_smul, Pi.zero_apply] using congrFun e z
    exact (smul_eq_zero.1 this).resolve_left fun e => hl (by rw [Units.val_eq_one.1 (sub_eq_zero.1 e), one_pow])) big
  obtain ⟨h, hh, nh⟩ := SetLike.not_le_iff_exists.1 big
  obtain ⟨g, ⟨g1, gε⟩, ne⟩ := exists_pair hz hε hl irr hh.1 hb nh nb
  obtain ⟨q, -, d, unr, -, new, ev⟩ := Bundle.exists_prime (A := A) (ν := ι) (κ := κ) (H := (epsKer p).subgroupOf _) (g := g)
    ⟨fun x hx => (ramKer_le_iff lev.stable (L := epsKer p) (isClosed_singleton.preimage (eps p).continuous)).2
      (fun w hw _ h => Place.eps_eq_one_of_mem_I (fun e => hw (lev.pPlaces_subset e)) h.1) hx, fun _ h => h, gε⟩ lev subset_rfl (one_mem _)
  rw [one_mul] at ev
  have hq : q.w ∉ S := by simpa using new 1
  have := finite_cocycles hK.1 lev rep
  have := finite_cocycles hK.1 (lev.union (q.w.isPrimeSet_prime _)) (rep.mono Set.subset_union_left)
  obtain ⟨P, hP⟩ : ∃ P : Submodule κ (K.toSubgroup → ι → κ), ∀ y, y ∈ P ↔ y (inK _ q.φ) ⬝ᵥ b (inK _ q.φ) = 0 :=
    ⟨LinearMap.ker (dotProductEquiv κ ι (b (inK _ q.φ)) ∘ₗ LinearMap.proj (inK _ q.φ)), fun y => by rw [dotProduct_comm]; rfl⟩
  obtain ⟨m, hm⟩ := exists_slope (ρ.cocycles A (S ∪ q.w.prime K) ⊓ W ⊓ P) (LinearMap.proj (inK _ q.τ)) (LinearMap.proj (inK _ q.φ)) hθ
  refine ⟨q, m, d, new, (ext_iff_mulVec.2 fun x => sub_left_injective (ev ρ _ (rep.cobd x))).trans g1, fun N le sl =>
    (hm N (le_inf le fun y hy => ?_) sl).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge ?_ fun k => ne ?_))⟩
  · simpa [hP, mem_slope.1 (sl hy), θ0] using rcp q d hq unr y (le hy).1 (le hy).2
  · rintro y ⟨⟨⟨a : IsContCocycle _ _ _ _, hW⟩, -⟩, e : y (inK _ q.τ) = 0⟩
    refine ⟨⟨a.mul, a.cont, fun x ⟨w, hw, hx⟩ => ?_⟩, hW⟩
    by_cases m : w ∈ q.w.prime K
    swap; · exact a.unr x ⟨w, not_or_intro hw m, hx⟩
    obtain ⟨k, hk, rfl⟩ := m
    lift k to K.toSubgroup using hk
    obtain ⟨x, rfl⟩ : ∃ y, k * y * k⁻¹ = x := (MulAut.conj k).surjective x
    have hx : ↑x ∈ q.w.I := by simpa [mul_assoc] using Place.mem_I_smul.1 hx
    obtain ⟨x', h1 : y x' = 0, h2⟩ := d.isTau.I_le d.moving (isClosed_map_subtype (H := a.zeros) a.cont.isClosed_zero) ⟨_, e, Bundle.coe_τ d⟩ ⟨hx, x.2⟩
    rw [a.conj k (by simp [rep.unr x ⟨_, hq, hx⟩]), ← Subtype.ext h2, h1, map_zero]
  · rw [← ev ρ h hh.1, ← ev _ b hb]; exact (hP h).1 (k hh).1.2

theorem Bal.exists_kill (bal : Bal A ρ S W) : ∃ (n : ℕ) (Q : Fin n → Marked p) (t : Fin n → ℕ), IsNew K S Q ∧ (∀ i, ρ (inK K (Q i).φ) = 1) ∧
    ρ.cocycles A (S ∪ primes K Q) ⊓ (W ⊓ ⨅ i, slope ι _ (Q i) (θ (t i))) ≤ LinearMap.range (cobd ρ.lin) := by
  by_contra! H
  suffices ∀ r (n : ℕ) (Q : Fin n → Marked p) (t : Fin n → ℕ), IsNew K S Q → (∀ i, ρ (inK K (Q i).φ) = 1) →
      r ≤ finrank κ ↥(ρ.cocycles A (S ∪ primes K Q) ⊓ (W ⊓ ⨅ i, slope ι _ (Q i) (θ (t i)))) from
    Nat.not_succ_le_self _ (this _ 0 ![] ![] ⟨finZeroElim, finZeroElim, finZeroElim⟩ finZeroElim)
  refine Nat.rec (by simp) fun r ih n Q t new one => ?_
  obtain ⟨q, m, d, nw, o, lt⟩ := (bal.union (balanced_iInf_slope rep new one _) lev.stable
    (Set.disjoint_right.2 fun _ => Bundle.not_mem_of_primes new lev.stable)).step hz hε hl irr hK (Bundle.level lev Q)
      (rep.mono Set.subset_union_left) hθ θ0 (H n Q t new one)
  refine (ih _ (vecCons q Q) (vecCons m t) (Bundle.isNew_cons new d nw) (Fin.cases o one)).trans_lt (lt _ ?_ ?_)
  · exact inf_le_inf (cocycles_mono (Set.union_subset (fun _ h => .inl (.inl h)) (Set.iUnion_subset
      (Fin.cases (fun _ => .inr) fun i _ h => .inl (.inr (Set.mem_iUnion.2 ⟨i, h⟩))))))
      (inf_le_inf_left _ (le_iInf fun i => iInf_le_of_le i.succ le_rfl))
  · exact inf_le_right.trans (inf_le_right.trans (iInf_le_of_le 0 le_rfl))

end ArtinAllFields.EF.MC.Annihilation
