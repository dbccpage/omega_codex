import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Parabolic.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open Function CategoryTheory Topology ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.FlagStrata ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.Par

section Lemmas₂
variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
variable {X : Side p K} {B : Blk N M K} {fin : B.V.Finite} {R : Type} [CommRing R] [Algebra ℤ_[p] R] {S : Set (Pl K)}
  {δ : Fin N → (Af K)ˣ →* Rˣ} {J : Subgroup (GA K M)}

theorem mem_stabAt {h : GA K N} {g : GA K M} {t : Fin N → (Af K)ˣ} (k : B.IsTri X (part S h) g t) (hg : g ∈ J)
    (hc : part Sᶜ h ∈ cong p K N) : h ∈ stabAt X B fin S J := by
  refine ⟨⟨Par.tri_mem k, hc⟩, ⟨⟨part S h, Par.tri_mem k⟩, ?_, rfl⟩⟩
  show blockProjection₃ X B fin ⟨part S h, Par.tri_mem k⟩ ∈ J
  rw [(Par.tri_unique (isTri_blockProjection X B fin ⟨part S h, Par.tri_mem k⟩) k).1]
  exact hg

theorem chiAt_tri (h : stabAt X B fin S J) {g : GA K M} {t : Fin N → (Af K)ˣ} (k : B.IsTri X (part S h.1) g t) :
    chiAt X B fin S R δ J h = X.wt S δ t * (Par.nu R X B g)⁻¹ := by
  obtain ⟨eg, et⟩ := Par.tri_unique (isTri_blockProjection X B fin (stabToParabolic X B fin S J h)) k
  simp [chiAt, eg, et]

theorem part_comm (S : Set (Pl K)) (x y : GA K N) : Commute (part S x) (part Sᶜ y) :=
  ga_ext fun v => by by_cases h : v ∈ S <;> simp [h]

theorem tri_stabAt (h : stabAt X B fin S J) :
    B.IsTri X (part S h.1) (blockProjection₃ X B fin (stabToParabolic X B fin S J h)) (offBlockDiagonal X B fin (stabToParabolic X B fin S J h)) :=
  isTri_blockProjection X B fin (stabToParabolic X B fin S J h)

omit [Fact p.Prime] in
theorem block_mem (h : stabAt X B fin S J) : blockProjection₃ X B fin (stabToParabolic X B fin S J h) ∈ J := by
  obtain ⟨x, hx, he⟩ := h.2.2
  have e : x = stabToParabolic X B fin S J h := Subtype.ext he
  exact e ▸ hx

section dict
variable {W₀ : Type} [AddCommGroup W₀] [Module R W₀]

theorem compactInd_apply_mul_of_part_mem {F : (compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀)} {g b : GA K M} (hb : part B.V b ∈ J) : F.1 (g * b) = F.1 g := by
  simpa using F.2.1 (b, ⟨part B.V b, hb⟩, (1 : R)) ⟨rfl, rfl⟩ g

theorem compactInd_apply_part₂ (F : (compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀)) (g : GA K M) : F.1 (part B.V g) = F.1 g := by
  have e : part B.V (g⁻¹ * part B.V g) ∈ J := by simp [part_part, one_mem]
  simpa using compactInd_apply_mul_of_part_mem (F := F) (g := g) e

theorem blockCoefficients_equivariant (fin : B.V.Finite) {f : GA K N → (compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀)}
    (hf : f ∈ blockCoefficients X S δ B ((compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀))) {b : GA K N} {g : GA K M}
    {t : Fin N → (Af K)ˣ} (k : B.IsTri X (part S b) g t) (x : GA K N) (y : GA K M) :
    ((X.wt S δ t)⁻¹ * Par.nu R X B g).val • (f (x * part S b)).1 (g⁻¹ * y) = (f x).1 y := by
  have := (hf.1 x).1 (b, g, _) ((Par.mem_rel fin).2 ⟨t, k, rfl⟩) 1
  simp only [one_mul, map_one, mul_one] at this
  exact congrFun (congrArg Subtype.val this) y

theorem blockCoefficients_mul_part_compl {f : GA K N → (compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀)}
    (hf : f ∈ blockCoefficients X S δ B ((compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀))) {b : GA K N} (hb : part Sᶜ b ∈ cong p K N)
    (x : GA K N) : f (x * part Sᶜ b) = f x := by
  simpa [part_part] using hf.2.1 _ hb x

theorem isInd_ev (hδ : IsChar p S δ) (le : B.V ⊆ wild p K) (hJ : IsCompactOpenSubgroupAt B.V J) {ι : GA K M →* GA K N} (cι : Continuous ι)
    (hιs : ∀ g, part S (ι g) = ι g) (hιt : ∀ g, B.IsTri X (ι g) (part B.V g) 1)
    {f : GA K N → (compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀)}
    (hf : f ∈ blockCoefficients X S δ B ((compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀))) :
    Ind.IsInd (chiAt X B fin S R δ J) fun a => (f a).1 1 := by
  have leS : B.V ⊆ S := le.trans hδ.lev.wild
  refine ⟨fun a h => ?_, ?_, ?_⟩
  ·
    obtain ⟨hb, hc⟩ := h.2.1
    have k := tri_stabAt h
    have mJ := block_mem h
    have u : f (a * h.1) = f (a * part S h.1) := by
      conv_lhs => rw [← part_mul_compl S h.1, ← mul_assoc]
      exact blockCoefficients_mul_part_compl hf hc _
    have := blockCoefficients_equivariant fin hf k a 1
    have i1 : ∀ F : (compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀), F.1 ((blockProjection₃ X B fin (stabToParabolic X B fin S J h))⁻¹ * 1) = F.1 1 :=
      fun F => by
        have e := compactInd_apply_mul_of_part_mem (F := F) (g := 1) (b := (blockProjection₃ X B fin (stabToParabolic X B fin S J h))⁻¹)
          (by rw [map_inv, hJ.at_ _ mJ]; exact inv_mem mJ)
        rw [one_mul] at e
        rw [mul_one]
        exact e
    rw [i1, ← u] at this
    rw [chiAt_tri h k, Units.smul_def]
    show (f (a * h.1)).1 1 = _
    rw [← this, smul_smul, ← Units.val_mul, mul_mul_mul_comm, mul_inv_cancel, inv_mul_cancel, one_mul, Units.val_one, one_smul]
  ·
    exact (Ind.lc_of_smooth hf.2.2.1).comp fun F => F.1 1
  ·
    obtain ⟨C, cC, zC⟩ := hf.2.2.2
    let C₁ : Set (GA K N) := part S '' (cong 1 K N : Set (GA K N)) * C
    have c₁ : IsCompact C₁ := ((isCompact_cong (p := 1)).image (continuous_part S)).mul cC
    have supp (F : (compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀)) : ∃ C', IsCompact C' ∧
        ∀ g, F.1 g ≠ 0 → ∃ b, part B.V b ∈ J ∧ g * b ∈ C' := by
      obtain ⟨C', k, z⟩ := F.2.2.2
      refine ⟨C', k, fun g n => by_contra fun no => n (z g fun q hq m => no ⟨q.1, ?_, m⟩)⟩
      rw [hq.1]; exact q.2.1.2
    choose C' kC' zC' using supp
    obtain ⟨T, hT⟩ : ∃ T : Finset ((compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀)), ∀ a ∈ C₁, f a ∈ T := by
      have : CompactSpace C₁ := isCompact_iff_compactSpace.1 c₁
      have := ((Ind.lc_of_smooth hf.2.2.1).comp_continuous (continuous_subtype_val (p := (· ∈ C₁)))).range_finite
      exact ⟨this.toFinset, fun a m => this.mem_toFinset.2 ⟨⟨a, m⟩, rfl⟩⟩
    refine ⟨C₁ * ι '' ⋃ F ∈ T, C' F, c₁.mul ((T.finite_toSet.isCompact_biUnion fun F _ => kC' F).image cι), fun a n => ?_⟩
    obtain ⟨b, m, k⟩ := BorelIwasawa.iwasawa a
    obtain ⟨g, t, tri⟩ := Par.exists_tri X fin (Par.borel_le_parabolic m)
    have tri' : B.IsTri X (part S b) g fun i => part S (t i) := Par.tri_on tri leS
    have mc : part Sᶜ a ∈ C := by_contra fun h => n (by simp [zC a h])
    have mC : a * part S b ∈ C₁ := by
      refine ⟨part S (a * b), ⟨_, k, rfl⟩, part Sᶜ a, mc, ?_⟩
      exact ga_ext fun v => by by_cases h : v ∈ S <;> simp [h]
    have ne : (f (a * part S b)).1 g⁻¹ ≠ 0 := fun z => n (by
      have := blockCoefficients_equivariant fin hf tri' a 1
      rw [mul_one, z, smul_zero] at this
      exact this.symm)
    obtain ⟨j, hj, mj⟩ := zC' _ _ ne
    refine ⟨⟨part S b * ι (g⁻¹ * j), ?_⟩, ?_⟩
    · refine mem_stabAt (g := g * part B.V (g⁻¹ * j)) (t := (fun i => part S (t i)) * 1) ?_ ?_ ?_
      · rw [map_mul, hιs]
        simpa [part_part] using Par.tri_mul tri' (hιt (g⁻¹ * j))
      · rw [map_mul, map_inv, tri.at_, mul_inv_cancel_left]; exact hj
      · rw [← hιs (g⁻¹ * j), ← map_mul]; simp [part_part]
    · show a * (part S b * ι (g⁻¹ * j)) ∈ _
      rw [← mul_assoc]
      exact Set.mul_mem_mul mC ⟨_, Set.mem_biUnion (hT _ mC) mj, rfl⟩

theorem ind_law {φ : GA K N → W₀} (hφ : Ind.IsInd (chiAt X B fin S R δ J) φ) {h : GA K N} {g : GA K M}
    {t : Fin N → (Af K)ˣ} (k : B.IsTri X (part S h) g t) (hg : g ∈ J) (hc : part Sᶜ h ∈ cong p K N) (x : GA K N) :
    φ (x * h) = (X.wt S δ t * (Par.nu R X B g)⁻¹).val • φ x := by
  have m : h ∈ stabAt X B fin S J := mem_stabAt k hg hc
  have e : chiAt X B fin S R δ J ⟨h, m⟩ = X.wt S δ t * (Par.nu R X B g)⁻¹ := chiAt_tri ⟨h, m⟩ k
  exact (hφ.eqv x ⟨h, m⟩).trans (congrArg (fun c : Rˣ => c.val • φ x) e)

variable (R X B) in
abbrev evalOneInverse (ι : GA K M →* GA K N) (φ : GA K N → W₀) (a : GA K N) (g : GA K M) : W₀ := (Par.nu R X B g).val • φ (a * ι g)

theorem evalOneInverse_mem_indSub (hδ : IsChar p S δ) (le : B.V ⊆ wild p K) (hJ : IsCompactOpenSubgroupAt B.V J) {ι : GA K M →* GA K N} (cι : Continuous ι)
    (hιs : ∀ g, part S (ι g) = ι g) (hιt : ∀ g, B.IsTri X (ι g) (part B.V g) 1)
    {φ : GA K N → W₀} (hφ : Ind.IsInd (chiAt X B fin S R δ J) φ) (a : GA K N) :
    evalOneInverse X B R ι φ a ∈ indSub {b : GA K M × J × R | part B.V b.1 = b.2.1 ∧ b.2.2 = 1} (Rep.trivial R J W₀) := by
  have leS : B.V ⊆ S := le.trans hδ.lev.wild
  have eqv {h : GA K N} {g : GA K M} {t : Fin N → (Af K)ˣ} (k : B.IsTri X (part S h) g t) (hg : g ∈ J)
      (hc : part Sᶜ h ∈ cong p K N) (x : GA K N) : φ (x * h) = (X.wt S δ t * (Par.nu R X B g)⁻¹).val • φ x :=
    ind_law hφ k hg hc x
  have sm : ∀ᶠ x in 𝓝 1, ∀ a, φ (x * a) = φ a := hφ.smooth
  obtain ⟨C₀, c₀, z₀⟩ := hφ.cpt
  let F (a : GA K N) (g : GA K M) : W₀ := evalOneInverse X B R ι φ a g
  have nzero {a g} (n : F a g ≠ 0) : φ (a * ι g) ≠ 0 := fun e => n (by simp [F, e])
  refine ⟨fun ⟨b, j, r⟩ ⟨hb, hr⟩ g => ?_, ?_, ?_⟩
  · dsimp only at hb hr ⊢
    subst hr
    have e : φ (a * ι (g * b)) = (Par.nu R X B b)⁻¹.val • φ (a * ι g) := by
      rw [map_mul, ← mul_assoc, eqv (h := ι b) (g := part B.V b) (t := 1) (by rw [hιs]; exact hιt b) (hb ▸ j.2)
        (by rw [← hιs b]; simp [part_part]), map_one, one_mul, Par.nu_part X fin]
    simp only [evalOneInverse, e]; simp [smul_smul, mul_assoc]
  · have t : Filter.Tendsto (fun x : GA K M => a * ι x * a⁻¹) (𝓝 1) (𝓝 1) :=
      ((continuous_const.mul cι).mul continuous_const).tendsto' _ _ (by simp)
    have n1 : ∀ᶠ x in 𝓝 (1 : GA K M), Par.nu R X B x = 1 := by
      exact ((Par.nu_smooth X fin (R := R) (B := B) hδ.nil).eventually_eq 1).mono fun _ hx => hx.trans (MonoidHom.map_one _)
    filter_upwards [t.eventually sm, n1] with x hx hn g
    show (Par.nu R X B (x * g)).val • φ (a * ι (x * g)) = (Par.nu R X B g).val • φ (a * ι g)
    rw [map_mul, hn, one_mul, map_mul, ← hx (a * ι g)]
    simp [mul_assoc]
  · obtain ⟨π, τ, cπ, cτ, hπ⟩ := Par.exists_proj (B := B) X fin
    let D : Set (Par.blockParabolicSubgroup₃ B) := (↑) ⁻¹' (part S '' ((a⁻¹ * ·) '' C₀))
    have cD : IsCompact D :=
      Par.isClosed_parabolic.isClosedEmbedding_subtypeVal.isCompact_preimage ((c₀.image (continuous_const_mul a⁻¹)).image (continuous_part S))
    refine ⟨π '' D, cD.image cπ, fun g no => by_contra fun n => ?_⟩
    obtain ⟨h, mh⟩ := z₀ _ (nzero n)
    have k := tri_stabAt h
    have mJ := block_mem h
    set j := blockProjection₃ X B fin (stabToParabolic X B fin S J h) with ej
    have tx := Par.tri_mul (hιt g) k
    have mx : (⟨ι g * part S h.1, Par.tri_mem tx⟩ : Par.blockParabolicSubgroup₃ B) ∈ D :=
      ⟨_, ⟨_, mh, rfl⟩, by simp [mul_assoc, hιs]⟩
    refine no ((part B.Vᶜ g)⁻¹ * j, ⟨j, mJ⟩, 1) ⟨by simp [part_part, hJ.at_ _ mJ], rfl⟩ ⟨_, mx, ?_⟩
    rw [(Par.tri_unique (hπ _) tx).1]
    show part B.V g * j = g * ((part B.Vᶜ g)⁻¹ * j)
    rw [← mul_assoc]; congr 1
    rw [eq_mul_inv_iff_mul_eq]; exact part_mul_compl B.V g

theorem exists_inv (hδ : IsChar p S δ) (le : B.V ⊆ wild p K) (hJ : IsCompactOpenSubgroupAt B.V J) {ι : GA K M →* GA K N} (cι : Continuous ι)
    (hιs : ∀ g, part S (ι g) = ι g) (hιt : ∀ g, B.IsTri X (ι g) (part B.V g) 1)
    {φ : GA K N → W₀} (hφ : Ind.IsInd (chiAt X B fin S R δ J) φ) :
    ∃ f ∈ blockCoefficients X S δ B ((compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀)), (fun a => (f a).1 1) = φ := by
  have leS : B.V ⊆ S := le.trans hδ.lev.wild
  have eqv {h : GA K N} {g : GA K M} {t : Fin N → (Af K)ˣ} (k : B.IsTri X (part S h) g t) (hg : g ∈ J)
      (hc : part Sᶜ h ∈ cong p K N) (x : GA K N) : φ (x * h) = (X.wt S δ t * (Par.nu R X B g)⁻¹).val • φ x :=
    ind_law hφ k hg hc x
  have sm : ∀ᶠ x in 𝓝 1, ∀ a, φ (x * a) = φ a := hφ.smooth
  obtain ⟨C₀, c₀, z₀⟩ := hφ.cpt
  let F (a : GA K N) (g : GA K M) : W₀ := evalOneInverse X B R ι φ a g
  have nzero {a g} (n : F a g ≠ 0) : φ (a * ι g) ≠ 0 := fun e => n (by simp [F, e])
  have mem := evalOneInverse_mem_indSub hδ le hJ cι hιs hιt hφ
  refine ⟨fun a => ⟨F a, mem a⟩, ⟨fun x => ⟨fun ⟨b, g, r⟩ hr a => ?_, ?_, ?_⟩, fun u hu a => ?_, ?_, ?_⟩, ?_⟩
  ·
    obtain ⟨t, k, rfl⟩ := (Par.mem_rel fin).1 hr
    refine Subtype.ext (funext fun y => ?_)
    show ((X.wt S δ t)⁻¹ * Par.nu R X B g).val • F (x * part S (a * b)) (g⁻¹ * y) = F (x * part S a) y
    have e0 : (ι y)⁻¹ * (part S b * ι (g⁻¹ * y)) = part S ((ι y)⁻¹ * (b * ι (g⁻¹ * y))) := by simp [hιs]
    have kk : B.IsTri X (part S ((ι y)⁻¹ * (b * ι (g⁻¹ * y)))) 1 t := by
      have := Par.tri_mul (hιt y⁻¹) (Par.tri_mul k (hιt (g⁻¹ * y)))
      rw [← e0]
      simpa [k.at_, part_part] using this
    have hc : part Sᶜ ((ι y)⁻¹ * (part S b * ι (g⁻¹ * y))) ∈ cong p K N := by
      rw [e0]; simp [part_part]
    have := eqv (h := (ι y)⁻¹ * (part S b * ι (g⁻¹ * y))) (by rw [e0, part_part, Set.inter_self]; exact kk) (one_mem J) hc
      (x * part S a * ι y)
    rw [map_one, inv_one, mul_one, ← mul_assoc, mul_inv_cancel_right] at this
    simp only [F, map_mul, smul_smul, ← Units.val_mul]
    simp only [mul_assoc, map_mul] at this ⊢
    rw [this, smul_smul, ← Units.val_mul]
    congr 2
    · rw [map_inv, mul_inv_cancel_left]
      simp [mul_comm, mul_left_comm]
    · simp [mul_assoc]
  · have t : Filter.Tendsto (fun y => x * part S y * x⁻¹) (𝓝 1) (𝓝 1) :=
      ((continuous_const.mul (continuous_part S)).mul continuous_const).tendsto' _ _ (by simp)
    filter_upwards [t.eventually sm] with y hy a
    refine Subtype.ext (funext fun g => ?_)
    show F (x * part S (y * a)) g = F (x * part S a) g
    simp only [F, evalOneInverse]; congr 1
    rw [← hy (x * part S a * ι g)]
    simp [mul_assoc]
  · refine ⟨_, isCompact_cong (p := 1), fun a n => ?_⟩
    obtain ⟨b, m, k⟩ := BorelIwasawa.iwasawa a
    obtain ⟨g, t, tri⟩ := Par.exists_tri X fin (Par.borel_le_parabolic m)
    exact (n (b, g, _) ((Par.mem_rel fin).2 ⟨_, Par.tri_on tri leS, rfl⟩) k).elim
  · refine Subtype.ext (funext fun g => ?_)
    show F (a * part Sᶜ u) g = F a g
    simp only [F, evalOneInverse]; congr 1
    rw [mul_assoc, ← hιs g, ← (part_comm S (ι g) u).eq, ← mul_assoc, hιs g,
      eqv (h := part Sᶜ u) (g := 1) (t := 1) (by simpa [part_part] using Par.tri_one) (one_mem J)
        (by simpa [part_part] using part_mem_cong _ hu)]
    simp
  · filter_upwards [sm] with y hy a
    refine Subtype.ext (funext fun g => ?_)
    show F (y * a) g = F a g
    simp only [F, evalOneInverse]; congr 1
    rw [mul_assoc, hy]
  · refine ⟨part Sᶜ '' C₀ * (cong p K N : Set (GA K N)), (c₀.image (continuous_part Sᶜ)).mul (isCompact_cong (p := p)), fun a n => ?_⟩
    refine Subtype.ext (funext fun g => by_contra fun ne => ?_)
    obtain ⟨h, mh⟩ := z₀ _ (nzero ne)
    refine n ⟨_, ⟨_, mh, rfl⟩, _, (cong p K N).inv_mem h.2.1.2, ?_⟩
    rw [← hιs g]
    simp [part_part]
  · funext a
    show F a 1 = φ a
    simp [F, evalOneInverse]


end dict
end Lemmas₂

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
variable (X : Side p K) (B : Blk N M K) (fin : B.V.Finite)

section statements
variable {R : Type} [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ}

set_option linter.unusedSectionVars false in

theorem ev_one (hδ : IsChar p S δ) (le : B.V ⊆ wild p K) {J : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J)
    (W₀ : Type) [AddCommGroup W₀] [Module R W₀] :
    Set.BijOn (fun (f : GA K N → (compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀)) (a : GA K N) => (f a).1 1)
      (blockCoefficients X S δ B ((compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀))) {φ | Ind.IsInd (chiAt X B fin S R δ J) φ} := by
  have leS : B.V ⊆ S := le.trans hδ.lev.wild
  obtain ⟨ι₀, cι₀, hι₀⟩ := Par.exists_levi (B := B) X fin
  obtain ⟨ι, cι, hιs, hιt⟩ : ∃ ι : GA K M →* GA K N, Continuous ι ∧
      (∀ g, part S (ι g) = ι g) ∧ ∀ g, B.IsTri X (ι g) (part B.V g) 1 :=
    ⟨(part S).comp ι₀, (continuous_part S).comp cι₀, fun g => by simp [part_part],
      fun g => by simpa [Pi.one_def] using Par.tri_on (hι₀ g).2 leS⟩
  refine ⟨fun f hf => isInd_ev hδ le hJ cι hιs hιt hf, fun f hf f' hf' e => ?_, fun φ hφ => exists_inv hδ le hJ cι hιs hιt hφ⟩
  have ev {f : GA K N → (compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀)}
      (hf : f ∈ blockCoefficients X S δ B ((compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀))) (a : GA K N) (g : GA K M) :
      (f a).1 g = (Par.nu R X B g).val • (f (a * ι g)).1 1 := by
    have := blockCoefficients_equivariant fin hf (b := ι g) (by rw [hιs]; exact hιt g) a (part B.V g)
    rw [hιs, inv_mul_cancel, map_one, inv_one, one_mul, Par.nu_part X fin, compactInd_apply_part₂] at this
    exact this.symm
  exact funext fun a => Subtype.ext (funext fun g => by rw [ev hf, ev hf']; exact congrArg _ (congrFun e (a * ι g)))

end statements
end ArtinAllFieldsProofs.StrataBlockAnnihilation
