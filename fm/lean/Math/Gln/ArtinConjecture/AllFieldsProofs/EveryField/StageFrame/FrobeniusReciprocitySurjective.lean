import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.ContinuousSection
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFieldsProofs.StepFrameModP
open CategoryTheory ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFieldsProofs.FineGroupModule

variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (S : Set (Pl K))

omit [Fact p.Prime] in
theorem cut_mul (c d : GroupTimesTorus n M K) : cut S B (c * d) = cut S B c * cut S B d := by
  ext <;> simp [cut, map_mul]

omit [Fact p.Prime] in
theorem cut_cut (c : GroupTimesTorus n M K) : cut S B (cut S B c) = cut S B c := by
  ext <;> simp [cut, part_part]

omit [Fact p.Prime] in
theorem cut_inv (c : GroupTimesTorus n M K) : cut S B c⁻¹ = (cut S B c)⁻¹ := by
  ext <;> simp [cut, map_inv]

omit [Fact p.Prime] in
theorem cut_one : cut S B (1 : GroupTimesTorus n M K) = 1 := by
  ext <;> simp [cut]

theorem cut_mem_set {c : GroupTimesTorus n M K} (h : c ∈ 𝔫.set S) : cut S B c ∈ 𝔫.set S := by
  simpa only [NeatLevel.set, Set.mem_setOf_eq, cut_cut] using h

variable (δ : Fin n → (Af K)ˣ →* Rˣ)

def rr (B : Blk n M K) (c : GroupTimesTorus n M K) : Rˣ := (X.wt S δ (cut S B c).2)⁻¹ * Par.nu R X B (cut S B c).1

theorem reciprocityAuxHom_mul (c d : GroupTimesTorus n M K) : rr X S δ B (c * d) = rr X S δ B c * rr X S δ B d := by
  simp only [rr, cut_mul, Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv]
  exact mul_mul_mul_comm _ _ _ _

theorem reciprocityAuxHom_one : rr X S δ B (1 : GroupTimesTorus n M K) = 1 := by simp [rr, cut_one]

variable {F : Type} [AddCommGroup F] [Module R F] (fin : B.V.Finite) (g : GA K n → F)

def phi (x : GA K n) (c : GroupTimesTorus n M K) : F := (rr X S δ B c : R) • g (x * part S (sect X S fin c))

variable {X 𝔫 S δ fin g} {T : Set (Pl K)} {w : GA K n → Rˣ}
  (hw : ∀ y (a : GroupTimesTorus n M K), a ∈ 𝔫.set S → B.IsTri X (part S y) a.1 a.2 → w y = (X.wt S δ a.2)⁻¹ * Par.nu R X B a.1)
  (le : S ⊆ T) (hVS : B.V ⊆ S) (hg : g ∈ coef T (cong p K n) (pi p S T (piZero X 𝔫 S R F w)))
include hw le hVS hg

theorem weight_eq_one_of_isTri_one : ∀ z, B.IsTri X (part S z) 1 1 → w z = 1 := fun z h => by
  rw [hw z 1 (one_mem_set 𝔫) h]; simp

theorem phi_one (x : GA K n) : phi X S δ fin g x 1 = g x := by
  have k := tri_sect X S fin hVS 1
  rw [cut_one] at k
  have k1 : B.IsTri X (part S (1 : GA K n)) (1 : GroupTimesTorus n M K).1 (1 : GroupTimesTorus n M K).2 := by simpa using Par.tri_one (X := X) (B := B)
  rw [phi, reciprocityAuxHom_one, Units.val_one, one_smul, pi_congr X 𝔫 (weight_eq_one_of_isTri_one hw le hVS hg) fin le hg k k1 x, map_one, mul_one]

theorem phi_set (x : GA K n) (c : GroupTimesTorus n M K) {s : GroupTimesTorus n M K} (hs : s ∈ 𝔫.set S) : phi X S δ fin g x (c * s) = phi X S δ fin g x c := by
  have k := tri_sect X S fin hVS (c * s)
  have k2 := Par.tri_mul (tri_sect X S fin hVS c) (tri_sect X S fin hVS s)
  rw [← map_mul, ← Prod.fst_mul, ← Prod.snd_mul, ← cut_mul] at k2
  have hf : sect X S fin s ∈ 𝔫.fine X S := ⟨cut S B s, cut_mem_set 𝔫 S hs, tri_sect X S fin hVS s⟩
  have e := pi_fine X 𝔫 le hg hf (x * part S (sect X S fin c))
  rw [hw _ _ (cut_mem_set 𝔫 S hs) (tri_sect X S fin hVS s)] at e
  rw [phi, phi, pi_congr X 𝔫 (weight_eq_one_of_isTri_one hw le hVS hg) fin le hg k k2 x, map_mul, ← mul_assoc, reciprocityAuxHom_mul, Units.val_mul, mul_smul]
  exact congrArg _ e

omit hw le hg in
theorem cut_of_tri {y : GA K n} {c : GroupTimesTorus n M K} (h : B.IsTri X (part S y) c.1 c.2) : cut S B c = c := by
  rw [Par.isTri_iff] at h
  refine Prod.ext (Lc.ga_ext fun v => ?_) (funext fun i => ?_)
  · show Lc.evG v (part B.V c.1) = Lc.evG v c.1
    rw [Lc.evalGL_part]; split_ifs with hv
    · rfl
    · exact Units.ext (((h v).2.1.trans (by simp [Par.bl, hv])).symm)
  · show part {v ∈ S | ¬ B.Has v i} (c.2 i) = c.2 i
    refine Lc.idele_ext fun v => ?_
    rw [Lc.evalUnits_part]; split_ifs with hv
    · rfl
    have : Par.nv X v (c.2 i) = 1 := by
      rw [(h v).2.2 i]
      by_cases hS : v ∈ S
      · have k : B.Has v i := by by_contra k; exact hv ⟨hS, k⟩
        simp [Par.dl, k]
      · simp [Lc.evalGL_part, hS, Par.dl]
    exact ((Par.localValue_eq_iff.1 (this.trans Par.localValue_one.symm)).trans (map_one _)).symm

theorem phi_tor {y₀ : GA K n} {c₀ : GroupTimesTorus n M K} {r₀ : R} (m : (y₀, c₀, r₀) ∈ torRel X S δ B id) (z : GA K n) (c : GroupTimesTorus n M K) :
    r₀ • phi X S δ fin g (z * part S y₀) (c₀⁻¹ * c) = phi X S δ fin g z c := by
  obtain ⟨k₀, rfl⟩ := (torRel_iff X δ fin).1 m
  have e₀ := cut_of_tri hVS k₀
  have k := tri_sect X S fin hVS c
  have k2 := Par.tri_mul k₀ (tri_sect X S fin hVS (c₀⁻¹ * c))
  rw [← map_mul, cut_mul, cut_inv, e₀, ← Prod.fst_mul, ← Prod.snd_mul, ← mul_assoc, mul_inv_cancel, one_mul] at k2
  have r₀e : (X.wt S δ c₀.2)⁻¹ * Par.nu R X B c₀.1 = rr X S δ B c₀ := by rw [rr, e₀]
  rw [phi, phi, r₀e, ← mul_smul, ← Units.val_mul, ← reciprocityAuxHom_mul, ← mul_assoc, mul_inv_cancel, one_mul, mul_assoc, ← map_mul,
    pi_congr X 𝔫 (weight_eq_one_of_isTri_one hw le hVS hg) fin le hg k2 k z]

omit hw le hVS in
theorem phi_left : ∀ᶠ x' in nhds (1 : GA K n), ∀ a c, phi X S δ fin g (x' * a) c = phi X S δ fin g a c :=
  hg.2.2.1.mono fun x' h a c => by rw [phi, phi, mul_assoc, h]

omit hw hVS in
theorem coef_mul_part_sdiff {u : GA K n} (hu : u ∈ cong p K n) (x : GA K n) : g (x * part (T \ S) u) = g x := by
  obtain ⟨h', hh', e⟩ := Submodule.mem_map.1 (hg.1 x)
  have e' (a : GA K n) : h' (part T a) = g (x * part T a) := congrFun e a
  have k := hh'.2.1 (part T u) (Lc.part_mem_cong T hu) 1
  rw [one_mul, part_part] at k
  have s1 : Sᶜ ∩ T = T \ S := by ext; simp [and_comm]
  have s2 : part T (part (T \ S) u) = part (T \ S) u := by rw [part_part, Set.inter_eq_right.2 Set.diff_subset]
  rw [s1] at k
  rw [← s2, ← e', s2, k, ← map_one (part T), e', map_one, mul_one]

omit [Fact p.Prime] hw le hVS hg in
theorem part_comm (x y : GA K n) : part S x * part Sᶜ y = part Sᶜ y * part S x :=
  Lc.ga_ext fun v => by simp only [map_mul, Lc.evalGL_part]; by_cases h : v ∈ S <;> simp [h]

omit [Fact p.Prime] hw hVS hg in
theorem part_compl_split (y : GA K n) : part Sᶜ y = part (T \ S) y * part Tᶜ y :=
  Lc.ga_ext fun v => by
    simp only [map_mul, Lc.evalGL_part]
    by_cases h : v ∈ S
    · simp [h, le h]
    · by_cases h' : v ∈ T <;> simp [h, h']

omit hw in
theorem phi_right {u : GA K n} (hu : u ∈ cong p K n) (a : GA K n) (c : GroupTimesTorus n M K) : phi X S δ fin g (a * part Sᶜ u) c = phi X S δ fin g a c := by
  rw [phi, phi, mul_assoc, ← part_comm, ← mul_assoc, part_compl_split (S := S) (T := T) (y := u), ← mul_assoc, hg.2.1 u hu, coef_mul_part_sdiff le hg hu]
  exact le

omit hw hVS in
theorem phi_ind_smooth (x₀ : GA K n) :
    ∀ᶠ a' in nhds (1 : GA K n), ∀ a c, phi X S δ fin g (x₀ * part S (a' * a)) c = phi X S δ fin g (x₀ * part S a) c := by
  obtain ⟨h', hh', e⟩ := Submodule.mem_map.1 (hg.1 x₀)
  have e' (a : GA K n) : h' (part T a) = g (x₀ * part T a) := congrFun e a
  have pT (a : GA K n) : part T (part S a) = part S a := by rw [part_part, Set.inter_eq_right.2 le]
  filter_upwards [((Lc.continuous_part S).tendsto' 1 1 (map_one _)).eventually hh'.2.2.1] with a' k a c
  have key (v : GA K n) : g (x₀ * part S a' * part S v) = g (x₀ * part S v) := by
    rw [mul_assoc, ← map_mul, ← pT (a' * v), ← e', pT, map_mul, k, ← pT v, e', pT]
  have := key (a * sect X S fin c)
  simp only [map_mul, ← mul_assoc] at this
  simp only [phi, map_mul, ← mul_assoc, this]

omit hw le hg in
theorem tor_of_fine (c : GroupTimesTorus n M K) {y : GA K n} (hy : y ∈ 𝔫.fine X S) : ∃ b ∈ torRel X S δ B id, b.1 = sect X S fin c * y := by
  obtain ⟨ab, -, kb⟩ := hy
  have k := Par.tri_mul (tri_sect X S fin hVS c) kb
  rw [← map_mul (part S)] at k
  exact ⟨(sect X S fin c * y, (cut S B c * ab), ((X.wt S δ (cut S B c * ab).2)⁻¹ * Par.nu R X B (cut S B c * ab).1).val),
    (torRel_iff X δ fin).2 ⟨k, rfl⟩, rfl⟩

omit hw in
theorem phi_supp (x₀ : GA K n) : ∃ C, IsCompact C ∧ ∀ a, (∀ b ∈ torRel X S δ B id, a * b.1 ∉ C) →
    ∀ c, phi X S δ fin g (x₀ * part S a) c = 0 := by
  obtain ⟨h', hh', e⟩ := Submodule.mem_map.1 (hg.1 x₀)
  have e' (a : GA K n) : h' (part T a) = g (x₀ * part T a) := congrFun e a
  have pT (a : GA K n) : part T (part S a) = part S a := by rw [part_part, Set.inter_eq_right.2 le]
  obtain ⟨C, hC, sC⟩ := (hh'.1 1).2.2
  refine ⟨C, hC, fun a hn c => ?_⟩
  have z : h' (1 * part S (a * sect X S fin c)) = 0 := sC (a * sect X S fin c) fun b hb => by
    obtain ⟨b', m, eb⟩ := tor_of_fine (𝔫 := 𝔫) (δ := δ) (fin := fin) hVS c hb.1
    rw [mul_assoc, ← eb]
    exact hn b' m
  rw [one_mul, ← pT, e', pT, map_mul, ← mul_assoc] at z
  rw [phi, z, smul_zero]

omit hw le hVS hg in
theorem continuous_cut : Continuous (cut S B : GroupTimesTorus n M K → GroupTimesTorus n M K) :=
  ((Lc.continuous_part B.V).comp continuous_fst).prodMk
    (continuous_pi fun i => (Lc.continuous_part _).comp ((continuous_apply i).comp continuous_snd))

omit hw le hVS hg in
theorem isLocallyConstant_rr (fin' : B.V.Finite) (hδ : IsChar p S δ) : IsLocallyConstant (rr X S δ B) :=
  ((Par.wt_smooth X hδ.nil hδ.smooth).comp_continuous (continuous_snd.comp (continuous_cut (S := S) (B := B)))).inv.mul
    ((Par.nu_smooth X fin' hδ.nil).comp_continuous (continuous_fst.comp (continuous_cut (S := S) (B := B))))

omit hw le hVS hg in
theorem sect_part (c : GroupTimesTorus n M K) : part S (sect X S fin c) = sect X S fin c := by rw [sect, part_part, Set.inter_self]

omit hw le hVS hg in
theorem continuous_sect : Continuous (sect X S fin) :=
  (Lc.continuous_part S).comp ((((levi_spec X fin).1.comp continuous_fst)).mul
    ((Lc.continuous_nat X).comp (Lc.continuous_diag_adelicGL.comp (continuous_snd.comp (continuous_cut (S := S) (B := B))))))

omit hw le hVS hg in
theorem sect_one : sect X S fin (1 : GroupTimesTorus n M K) = 1 := by simp [sect, cut_one]

theorem phi_smooth (hδ : IsChar p S δ) (x : GA K n) :
    ∀ᶠ c' in nhds (1 : GroupTimesTorus n M K), ∀ c, phi X S δ fin g x (c' * c) = phi X S δ fin g x c := by
  obtain ⟨h', hh', e⟩ := Submodule.mem_map.1 (hg.1 x)
  have e' (a : GA K n) : h' (part T a) = g (x * part T a) := congrFun e a
  have pT (a : GA K n) : part T (part S a) = part S a := by rw [part_part, Set.inter_eq_right.2 le]
  have r1 : ∀ᶠ c' in nhds (1 : GroupTimesTorus n M K), rr X S δ B c' = rr X S δ B 1 :=
    ((isLocallyConstant_rr (X := X) fin hδ).isOpen_fiber _).mem_nhds rfl
  filter_upwards [((continuous_sect (X := X) (S := S) (fin := fin)).tendsto' 1 1 (sect_one (X := X) (S := S) (fin := fin))).eventually hh'.2.2.1, r1]
    with c' k r c
  have k2 := Par.tri_mul (tri_sect X S fin hVS c') (tri_sect X S fin hVS c)
  rw [← map_mul (part S), ← Prod.fst_mul, ← Prod.snd_mul, ← cut_mul] at k2
  have hs : part T (sect X S fin c') = sect X S fin c' := by rw [← sect_part (X := X) (S := S) (fin := fin) c', pT]
  have key : g (x * (sect X S fin c' * part S (sect X S fin c))) = g (x * part S (sect X S fin c)) :=
    calc g (x * (sect X S fin c' * part S (sect X S fin c)))
        = g (x * part T (sect X S fin c' * part S (sect X S fin c))) := by rw [map_mul, hs, pT]
      _ = h' (part T (sect X S fin c' * part S (sect X S fin c))) := (e' _).symm
      _ = h' (sect X S fin c' * part S (sect X S fin c)) := by rw [map_mul, hs, pT]
      _ = h' (part S (sect X S fin c)) := k _
      _ = h' (part T (part S (sect X S fin c))) := by rw [pT]
      _ = g (x * part T (part S (sect X S fin c))) := e' _
      _ = g (x * part S (sect X S fin c)) := by rw [pT]
  rw [phi, phi, reciprocityAuxHom_mul, r, reciprocityAuxHom_one, one_mul, pi_congr X 𝔫 (weight_eq_one_of_isTri_one hw le hVS hg) fin le hg (tri_sect X S fin hVS (c' * c)) k2 x,
    map_mul, sect_part (X := X) (S := S) (fin := fin) c']
  exact congrArg _ key

omit hw le hVS hg in
theorem mem_set_iff_cut {c : GroupTimesTorus n M K} : c ∈ 𝔫.set S ↔ cut S B c ∈ 𝔫.set S := by
  simp only [NeatLevel.set, Set.mem_setOf_eq, cut_cut]

omit hw le hVS hg in
theorem phi_cut (x : GA K n) (c : GroupTimesTorus n M K) : phi X S δ fin g x (cut S B c) = phi X S δ fin g x c := by
  simp only [phi, rr, sect, cut_cut]
  rw [show levi X fin (cut S B c).1 = levi X fin c.1 from ((levi_spec X fin).2 c.1).1]

theorem phi_supp_set (x : GA K n) : ∃ C : Set (GroupTimesTorus n M K), IsCompact C ∧ ∀ c, (∀ s ∈ 𝔫.set S, c * s ∉ C) → phi X S δ fin g x c = 0 := by
  obtain ⟨h', hh', e⟩ := Submodule.mem_map.1 (hg.1 x)
  have e' (a : GA K n) : h' (part T a) = g (x * part T a) := congrFun e a
  have pT (a : GA K n) : part T (part S a) = part S a := by rw [part_part, Set.inter_eq_right.2 le]
  obtain ⟨C₀, hC₀, sC⟩ := (hh'.1 1).2.2
  obtain ⟨π, τ, cπ, cτ, kπ⟩ := Par.exists_proj X fin
  let C₁ : Set (Par.blockParabolicSubgroup₃ B) := Subtype.val ⁻¹' (part S '' C₀)
  have hC₁ : IsCompact C₁ :=
    (Par.isClosed_parabolic (B := B)).isClosedEmbedding_subtypeVal.isCompact_preimage (hC₀.image (Lc.continuous_part S))
  refine ⟨(fun z => (π z, τ z)) '' C₁, hC₁.image (cπ.prodMk cτ), fun c hc => ?_⟩
  rw [← phi_cut]
  by_contra hne
  have z : h' (1 * part S (sect X S fin (cut S B c))) ≠ 0 := by
    rw [one_mul, ← pT, e', pT]
    intro h0; exact hne (by rw [phi, h0, smul_zero])
  obtain ⟨b, ⟨⟨ab, mab, kb⟩, -⟩, hb⟩ := not_forall₂.1 (mt (sC (sect X S fin (cut S B c))) z)
  have hb' : sect X S fin (cut S B c) * b.1 ∈ C₀ := not_not.1 hb
  have k := Par.tri_mul (tri_sect X S fin hVS (cut S B c)) kb
  rw [← map_mul (part S), cut_cut] at k
  obtain ⟨e1, e2⟩ := Par.tri_unique (kπ ⟨_, Par.tri_mem k⟩) k
  have ms : c⁻¹ * (cut S B c * ab) ∈ 𝔫.set S := by
    rw [mem_set_iff_cut, cut_mul, cut_mul, cut_inv, cut_cut, inv_mul_cancel_left]
    exact cut_mem_set 𝔫 S mab
  refine hc _ ms ?_
  rw [mul_inv_cancel_left]
  exact ⟨⟨_, Par.tri_mem k⟩, ⟨_, hb', rfl⟩, Prod.ext e1 e2⟩

omit hw in
theorem phi_mem_basic (hδ : IsChar p S δ) (hw' : ∀ y (a : GroupTimesTorus n M K), a ∈ 𝔫.set S → B.IsTri X (part S y) a.1 a.2 → w y = (X.wt S δ a.2)⁻¹ * Par.nu R X B a.1)
    (x : GA K n) : phi X S δ fin g x ∈ indSub {b : GroupTimesTorus n M K × Unit × R | b.1 ∈ 𝔫.set S ∧ b.2.2 = 1} (Rep.trivial R Unit F) := by
  obtain ⟨C, hC, sC⟩ := phi_supp_set (𝔫 := 𝔫) hw' le hVS hg x
  refine ⟨fun b hb c => ?_, phi_smooth hw' le hVS hg hδ x, C, hC, fun c hc => sC c fun s hs => hc (s, (), 1) ⟨hs, rfl⟩⟩
  rw [hb.2, one_smul]
  exact phi_set hw' le hVS hg x c hb.1

omit hw hVS in
theorem phi_supp_off : ∃ C, IsCompact C ∧ ∀ a, part Sᶜ a ∉ C → ∀ c, phi X S δ fin g a c = 0 := by
  obtain ⟨CT, hCT, sT⟩ := hg.2.2.2
  have cover : CT ⊆ ⋃ x : CT, (x : GA K n) • (cong p K n : Set (GA K n)) := fun y hy =>
    Set.mem_iUnion.2 ⟨⟨y, hy⟩, 1, (cong p K n).one_mem, mul_one y⟩
  obtain ⟨t, ht⟩ := hCT.elim_finite_subcover _ (fun x => Lc.isOpen_cong.smul _) cover
  have sTS : Sᶜ ∩ T = T \ S := by ext; simp [and_comm]
  have ex (x : GA K n) : ∃ D, IsCompact D ∧ ∀ a, g (x * part T a) ≠ 0 → part (T \ S) a ∈ D := by
    obtain ⟨h', hh', e⟩ := Submodule.mem_map.1 (hg.1 x)
    obtain ⟨D, hD, sD⟩ := hh'.2.2.2
    refine ⟨D, hD, fun a ha => ?_⟩
    rw [← sTS, ← part_part]
    by_contra hn
    exact ha (by rw [← congrFun e a]; exact sD _ hn)
  choose D hD sD using ex
  refine ⟨(fun q : GA K n × GA K n × GA K n => (part (T \ S) q.1)⁻¹ * q.2.1 * q.2.2) '' (cong p K n ×ˢ (⋃ x ∈ t, D x.1) ×ˢ CT),
    ((Lc.isCompact_cong (p := p)).prod ((t.finite_toSet.isCompact_biUnion fun x _ => hD x.1).prod hCT)).image
      ((((Lc.continuous_part _).comp continuous_fst).inv.mul (continuous_fst.comp continuous_snd)).mul (continuous_snd.comp continuous_snd)), fun a ha c => ?_⟩
  by_contra hne
  have hg0 : g (a * part S (sect X S fin c)) ≠ 0 := fun h0 => hne (by rw [phi, h0, smul_zero])
  have m1 : part Tᶜ a ∈ CT := by
    by_contra hn
    refine hg0 (sT _ ?_)
    have : part Tᶜ (part S (sect X S fin c)) = 1 := Lc.ga_ext fun w => by
      rw [part_part, Lc.evalGL_part, map_one]; split_ifs with hw
      · exact absurd (le hw.2) hw.1
      · rfl
    rwa [map_mul, this, mul_one]
  obtain ⟨x, hxt, hmem⟩ := Set.mem_iUnion₂.1 (ht m1)
  obtain ⟨u, hu, hxu⟩ := Set.mem_smul_set.1 hmem
  have eq : a * part S (sect X S fin c) = x * part T (u * a * part S (sect X S fin c)) * part Tᶜ u := Lc.ga_ext fun w => by
    have hx := congrArg (Lc.evG w) hxu
    simp only [smul_eq_mul, map_mul, Lc.evalGL_part, Set.mem_compl_iff] at hx ⊢
    by_cases hw : w ∈ T
    · by_cases hs : w ∈ S
      · simp only [hw, hs, if_true, not_true_eq_false, if_false, mul_one] at hx ⊢
        simp only [← mul_assoc, hx, one_mul]
      · simp only [hw, hs, if_true, not_true_eq_false, if_false, mul_one] at hx ⊢
        simp only [← mul_assoc, hx, one_mul]
    · have hs : w ∉ S := fun h => hw (le h)
      simp only [hw, hs, if_true, not_false_eq_true, if_false, mul_one, one_mul] at hx ⊢
      exact hx.symm
  rw [eq, hg.2.1 u hu] at hg0
  have md := sD x.1 _ hg0
  refine ha ⟨(u, part (T \ S) (u * a * part S (sect X S fin c)), part Tᶜ a), ⟨hu, Set.mem_iUnion₂.2 ⟨x, hxt, md⟩, m1⟩, ?_⟩
  have z : part (T \ S) (part S (sect X S fin c)) = 1 := by
    rw [part_part]; exact Lc.ga_ext fun w => by rw [Lc.evalGL_part, map_one]; split_ifs with hw; exacts [absurd hw.2 hw.1.2, rfl]
  simp only [map_mul, z, mul_one, inv_mul_cancel_left]
  exact (part_compl_split (S := S) (T := T) (y := a) le).symm

theorem surj_of {V : Rep.{0} R (GroupTimesTorus n M K)} (E : V ≅ 𝔫.basic R S F) (hδ : IsChar p S δ)
    (hsupp : ∃ C, IsCompact C ∧ ∀ a, part Sᶜ a ∉ C → ∀ c, phi X S δ fin g a c = 0) :
    ∃ f ∈ coef S (cong p K n) (indSub (torRel X S δ B id) V), ∀ a, (E.hom.hom (f a)).1 1 = g a := by
  let Φ : GA K n → 𝔫.basic R S F := fun x => ⟨phi X S δ fin g x, phi_mem_basic le hVS hg hδ hw x⟩
  have hΦ (x : GA K n) (c : GroupTimesTorus n M K) : (Φ x).1 c = phi X S δ fin g x c := rfl
  have Φz {x : GA K n} (h : ∀ c, phi X S δ fin g x c = 0) : E.inv.hom (Φ x) = 0 := by
    rw [show Φ x = 0 from Subtype.ext (funext h)]; exact map_zero _
  have Φ0 {x x' : GA K n} (h : ∀ c, phi X S δ fin g x c = phi X S δ fin g x' c) : Φ x = Φ x' := Subtype.ext (funext h)
  refine ⟨fun a => E.inv.hom (Φ a), ⟨fun x₀ => ⟨fun b hb a => ?_, ?_, ?_⟩, fun u hu a => ?_, ?_, ?_⟩, fun a => ?_⟩
  · rw [← Rep.hom_comm_apply, ← map_smul]
    congr 1
    refine Subtype.ext (funext fun c => ?_)
    show b.2.2 • phi X S δ fin g (x₀ * part S (a * b.1)) (b.2.1⁻¹ * c) = phi X S δ fin g (x₀ * part S a) c
    rw [map_mul, ← mul_assoc]
    exact phi_tor hw le hVS hg hb _ c
  · exact (phi_ind_smooth le hg x₀).mono fun a' h a => congrArg E.inv.hom (Φ0 (h a))
  · obtain ⟨C, hC, sC⟩ := phi_supp (fin := fin) le hVS hg x₀
    exact ⟨C, hC, fun a ha => Φz (sC a ha)⟩
  · exact congrArg E.inv.hom (Φ0 (phi_right le hVS hg hu a))
  · exact (phi_left hg).mono fun x' h a => congrArg E.inv.hom (Φ0 (h a))
  · obtain ⟨C, hC, sC⟩ := hsupp
    exact ⟨C, hC, fun a ha => Φz (sC a ha)⟩
  · simp only [Iso.inv_hom_id_apply]
    exact phi_one hw le hVS hg a

end ArtinAllFieldsProofs.StepFrameModP
