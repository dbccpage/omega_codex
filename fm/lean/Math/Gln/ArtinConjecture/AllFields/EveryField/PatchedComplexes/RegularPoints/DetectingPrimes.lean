import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFields.GaloisPoints.VersalityProof
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.Undetected
noncomputable section
namespace ArtinAllFields.EF.Sh.RegularPoints
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Module Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {A k ι : Type} [CommRing A] [IsCNL A] [Field k] [Algebra A k]
  [Fintype ι] [DecidableEq ι] {S : F.Lev} {ρ : MatRep F.G ι k}

theorem mem_of_pKer {H : Subgroup F.G} (cl : IsClosed (H : Set F.G)) (unr : ∀ g ∈ inertiaOff F.G S.set, g ∈ H)
    (pw : ∀ x : F.G, ↑x ∈ EisensteinLadder.pKer S → x ^ p ∈ H) {x : F.G} (hx : ↑x ∈ EisensteinLadder.pKer S) : x ∈ H := by
  by_contra no
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (cl.isOpen_compl.preimage (continuous_const_mul x)) (by simpa)
  obtain ⟨N, nm, o, le, out⟩ : ∃ N : Subgroup F.G, N.Normal ∧ IsOpen (N : Set F.G) ∧ H.normalCore ≤ N ∧ x ∉ N :=
    ⟨H.normalCore ⊔ V.toSubgroup, inferInstance, Subgroup.isOpen_mono le_sup_right V.isOpen, le_sup_left, fun m => by
      obtain ⟨a, ha, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 m
      exact hV (V.toSubgroup.inv_mem hc) (by simpa using H.normalCore_le ha)⟩
  obtain ⟨s, hs⟩ := (o.preimage (continuous_pow p)).isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun U : {U // IsGalPExt p F.G U ∧ UnramOutside F.G U S.set} => Subtype.val ⁻¹' (U.1 : Set (𝔾 p)))
    (fun U => (U.1.isClosed_of_isOpen U.2.1.1).preimage continuous_subtype_val)
    (Set.disjoint_iff_inter_eq_empty.2 <| Set.eq_empty_of_forall_notMem fun g m => m.1 (le fun c => by
      rw [← conj_pow]; exact pw _ (Subgroup.mem_sInf.2 fun U h => h.1.3 c c.2 g (Set.mem_iInter.1 m.2 ⟨U, h⟩))))
  choose a ha using fun U : {U // IsGalPExt p F.G U ∧ UnramOutside F.G U S.set} => U.2.1.4
  refine out ((Subgroup.mem_map_iff_mem F.G.subtype_injective).1 (Subgroup.mem_sInf.1 hx (N.map F.G.subtype)
    ⟨⟨F.K.isOpen.isOpenMap_subtype_val _ o, Subgroup.map_subtype_le _, ?_, s.sup a + 1, fun g hg => ⟨⟨g, hg⟩ ^ p ^ (s.sup a + 1), ?_, rfl⟩⟩,
      fun w hw g m => ⟨⟨g, m.2⟩, le fun c => unr _ ⟨c.1 • w, fun h => hw (by simpa using S.isLevel.1.stable _ (inv_mem c.2) _ h),
        by simpa [Place.mem_I_smul, mul_assoc] using m.1⟩, rfl⟩⟩))
  · rintro g hg _ ⟨u, hu, rfl⟩
    exact ⟨_, nm.conj_mem u hu ⟨g, hg⟩, rfl⟩
  · rw [pow_succ, pow_mul]
    refine by_contra fun h => Set.eq_empty_iff_forall_notMem.1 hs.inter_eq _ ⟨h, Set.mem_iInter₂.2 fun U m => ?_⟩
    obtain ⟨c, e⟩ := pow_dvd_pow p (Finset.le_sup (f := a) m)
    rw [e, pow_mul]
    exact U.1.pow_mem (ha U g hg) c

variable (S) in
def ProP {X : Type} (f : F.G → X) : Prop := ∀ x : F.G, ↑x ∈ EisensteinLadder.pKer S → ∀ g, f (g * x) = f g

theorem ProP.one {X : Type} {f : F.G → X} (h : ProP S f) {x : F.G} (m : ↑x ∈ EisensteinLadder.pKer S) : f x = f 1 := by rw [← h x m 1, one_mul]

theorem ProP.inv {X : Type} {f : F.G → X} (h : ProP S f) : ProP S fun g => f g⁻¹ := fun x m g => by
  simpa [mul_assoc] using h (g * x⁻¹ * g⁻¹) (Subgroup.mem_sInf.2 fun U k => k.1.3 g g.2 _ (inv_mem (Subgroup.mem_sInf.1 m U k))) g⁻¹

structure Detects (𝓕 : Filter F.Lev) : Prop where
  deep : ∀ᶠ T in 𝓕, T.IsDeep
  test : ∀ S U, Gal.IsTest S U → ProP S (· ∈ U) → ∃ w, Fresh w S ∧ frob w ∈ U ∧ ∀ᶠ T in 𝓕, w ∈ T.primes

theorem fresh_of_mem {D : Setting p} {C : D.Cls} {S : D.K.Lev} {v : D.K.Prime} (a : v.place ∈ C.set) (m : v ∉ S.primes) : Fresh v S :=
  ⟨m, RankInduction₂.deep_of_mem a, (C.split _ a).trans D.Γ_le_K⟩

theorem detects_far {D : Setting p} (C : D.Cls) : Detects (RankInduction₂.far C) := ⟨RankInduction₂.far_isLevel.mono fun _ => And.right, fun S _ t i =>
  (RankInduction₂.far_frob (A := C) S t.isOpen t.conj (fun g m x h => (i x h g).mpr m) t.meets).imp fun _ h => ⟨fresh_of_mem h.1 h.2.1, h.2.2⟩⟩

variable {𝓕 : Filter F.Lev} {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem far_mem (dt : Detects 𝓕) (L : F.G → V →ₗ[k] k) (R : F.G → Prop)
    (h : ∀ y g, F.ε g = 1 → R g → L g y ≠ 0 → ∃ U, Gal.IsTest S U ∧ ProP S (· ∈ U) ∧ ∀ g ∈ U, R g ∧ L g y ≠ 0) :
    ∀ᶠ T in 𝓕, ∀ y, (∀ w ∈ T.primes, Fresh w S → R (frob w) → L (frob w) y = 0) → ∀ g, F.ε g = 1 → R g → L g y = 0 := by
  obtain ⟨N, hN, min⟩ := exists_minimal_of_wellFoundedLT (fun N : Submodule k V =>
    ∀ᶠ T in 𝓕, ∀ y, (∀ w ∈ T.primes, Fresh w S → R (frob w) → L (frob w) y = 0) → y ∈ N) ⟨⊤, .of_forall fun _ _ _ => trivial⟩
  refine hN.mono fun T H y hy g e r => by_contra fun ne => ?_
  obtain ⟨U, t, i, hU⟩ := h y g e r ne
  obtain ⟨w, f, m, ev⟩ := dt.test S U t i
  exact (hU _ m).2 (@min (N ⊓ LinearMap.ker (L (frob w))) ((hN.and ev).mono fun _ h y z => ⟨h.1 y z, z w h.2 f (hU _ m).1⟩) inf_le_left y (H y hy)).2

theorem Detects.cls (dt : Detects 𝓕) (Θ : F.G → V →ₗ[k] k) (h : ∀ y, Gal.Det.IsCls S A fun g => Θ g y) (i : ∀ y, ProP S fun g => Θ g y) :
    ∀ᶠ T in 𝓕, ∀ y, (∀ w ∈ T.primes \ S.primes, Θ (frob w) y = 0) → ∀ g, F.ε g = 1 → Θ g y = 0 :=
  (far_mem (S := S) dt Θ (fun _ => True) fun y g e _ ne => ⟨_, ⟨(h y).cont.isOpen_ne 0, fun g a c => by rwa [Set.mem_setOf, (h y).conj, inv_mul_cancel_left],
    fun g a c m => ((h y).unr g c m).trans_ne a, g, ne, e⟩, fun x m g => congrArg (· ≠ 0) (i y x m g), fun _ m => ⟨trivial, m⟩⟩).mono
    fun _ H y z g e => H y (fun w m f _ => z w (Finset.mem_sdiff.2 ⟨m, f.notMem⟩)) g e trivial

variable [CharP k p]

theorem proP_of_diff {f : F.G → k} (c : IsCont A f) (δ : F.G → F.G → k) (mul : ∀ g h, f (g * h) = f g + δ h g)
    (unr : ∀ h ∈ inertiaOff F.G S.set, ∀ g, δ h g = 0) (i : ∀ h, ProP S (δ h)) : ProP S f := by
  let H : Subgroup F.G := ⟨⟨⟨{x | ∀ g, f (g * x) = f g}, fun a b g => by rw [← mul_assoc, b, a]⟩, by simp⟩, fun {x} a g => by simpa using (a (g * x⁻¹)).symm⟩
  refine fun _ => mem_of_pKer (H := H) ?_ (fun h m g => by rw [mul, unr h m, add_zero]) fun x m g => ?_
  · change IsClosed {x | ∀ g, f (g * x) = f g}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun g => ⟨(c.isOpen_ne (f g)).preimage (continuous_const_mul g)⟩
  · have E (n : ℕ) : f (g * x ^ n) = f g + n * δ x g := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mul_assoc, mul, ih, i x (x ^ n) (pow_mem m n)]; push_cast; ring
    simp [E]

theorem proP_cocycle (i : ProP S ρ) {b} (h : b ∈ ρ.cocycles A S.set) : ProP S b := fun x m g => funext fun a =>
  proP_of_diff (h.cont.apply a) (fun x g => (ρ g *ᵥ b x) a) (by simp [h.mul]) (fun x m => by simp [h.unr x m]) (fun _ x m g => by simp only [i x m g]) x m g

theorem ProP.dual (i : ProP S ρ) : ProP S ρ.dual := fun x m g => congrArg transpose (i.inv x m g)

theorem proP_corner {b c : F.G → ι → k} {e} (hb : b ∈ ρ.cocycles A S.set) (i : ProP S c) (h : IsCorner A S b c e) : ProP S e :=
  proP_of_diff h.cont (fun x g => e x + c g⁻¹ ⬝ᵥ b x) (by simp [h.mul, add_assoc]) (fun x m => by simp [h.unr x m, hb.unr x m])
    fun _ x m g => by simp only [i.inv x m g]

theorem Detects.moves (dt : Detects 𝓕) (hρ : ρ.IsRep A S.set) (pl : Plain ρ) (pp : ProP S ρ)
    (hF : F.F1) (hS : S.L1) {σ r : Type} [Fintype σ] [DecidableEq σ] [Fintype r]
    {M : MatRep F.G (ι × σ) k} (hM : M.IsRep A S.set) (hK : ∀ g : F.G, ↑g ∈ EisensteinLadder.pKer S → M g = blockDiagonal fun _ => ρ g)
    (hΓ : ∀ g, F.ε g = 1 → M g = blockDiagonal fun _ => ρ g)
    {b} (hb : b ∈ M.cocycles A S.set)
    (bi : ∀ (a : σ → k) (m : ι → k), (∀ g, F.ε g = 1 → ∀ i, ∑ s, a s * b g (i, s) = (ρ g *ᵥ m - m) i) → a = 0)
    {c : r → F.G → ι × σ → k} (hc : ∀ i, c i ∈ M.dual.cocycles A S.set)
    (ci : ∀ a : r → k, ∑ i, a i • c i ∈ LinearMap.range (cobd M.dual.lin) → a = 0)
    (h0 : ∀ i, ∀ v ∈ S.primes, pairAt A b (c i) v = 0) :
    ∀ᶠ T in 𝓕, S ≤ T → ∃ ξ : (r → k) →ₗ[k] F.G → k, Function.Injective ξ ∧ ∀ a, ξ a ∈ T.homs k ∧
      (∀ v ∈ S.primes, ∀ g ∈ Dec v, ξ a g = 0) ∧ (∀ g ∈ inertiaOff F.G (F.prime ⁻¹' regPrimes S ρ T), ξ a g = 0) ∧
      ∀ b', IsLift A M b (ξ a) (regPrimes S ρ T) b' → ∀ i, ∑ v ∈ S.primes, pairAt A b' (c i) v = a i := by
  classical
  have pM : ProP S M := fun x m g => by
    rw [map_mul, hK x m, pp.one m, map_one, ← Pi.one_def, blockDiagonal_one, mul_one]
  choose e he using fun i => exists_corner hM hb (hc i) hF hS (h0 i)
  choose u hu using fun i => sum_pair_lift hM hb (hc i) (he i)
  have : FiniteDimensional k ((1 : MatRep F.G Unit k).cocycles A S.set) :=
    Selmer.finite_cocycles (K := F.K) (E.complex.mono F.le) S.isLevel (.one hρ.p_mem)
  obtain ⟨L, hL⟩ : ∃ L : F.G → (r → k) × (1 : MatRep F.G Unit k).cocycles A S.set →ₗ[k] k,
      ∀ g y, L g y = ∑ i, y.1 i * theta M b (c i) (e i) g + y.2.1 g () :=
    ⟨fun g => (Fintype.linearCombination k fun i => theta M b (c i) (e i) g).coprod
      ⟨⟨fun y => y.1 g (), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hc' (a : r → k) : ∑ i, a i • c i ∈ M.dual.cocycles A S.set := Submodule.sum_smul_mem _ _ fun i _ => hc i
  have K (y) : ∃ e', (∀ g, L g y = theta M b (∑ i, y.1 i • c i) e' g) ∧ IsCorner A S b (∑ i, y.1 i • c i) e' := by
    obtain ⟨a, η, hη⟩ := y
    refine ⟨fun g => ∑ i, a i * e i g + η g (), fun g => ?_, fun g h => ?_,
      (IsCont.sum _ fun i _ => (IsCont.const _).mul (he i).cont).add (hη.cont.apply _), fun g hg => by simp [(he _).unr g hg, hη.unr g hg]⟩
    · simp [hL, theta, sum_dotProduct, mul_sub]; ring
    · simp [(he _).mul, hη.mul, sum_dotProduct, mul_add, Finset.sum_add_distrib]; ring
  choose e' q he' using K
  filter_upwards [far_mem (S := S) dt L (fun g => (ρ g - 1).det ≠ 0) fun y g ε r h =>
    ⟨_, GaloisPointDerivations.isTest_theta hM hb (hc' _) (he' y) (GaloisPointDerivations.isTest_reg pl hρ) ⟨r, hΓ g ε ▸ GaloisPointDerivations.block_reg r, q y g ▸ h⟩ ε,
      fun x m g => by
        have pc := proP_cocycle pM.dual (hc' y.1)
        simp only [Set.mem_inter_iff, Set.mem_setOf, theta, pp x m g, pM x m g, proP_cocycle pM hb x m g, pc.inv x m g, proP_corner hb pc (he' y) x m g],
      fun g h => ⟨h.1, q y g ▸ h.2.2⟩⟩] with T H le
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset F.Prime, ∀ w, w ∈ Q ↔ w ∈ T.primes ∧ Fresh w S ∧ (ρ (frob w) - 1).det ≠ 0 :=
    ⟨T.primes.filter fun w => Fresh w S ∧ (ρ (frob w) - 1).det ≠ 0, fun _ => Finset.mem_filter⟩
  have eQ : regPrimes S ρ T = (S.primes ∪ Q : Finset F.Prime) := by ext; simp [regPrimes, hQ]
  obtain ⟨ξ, hξ⟩ := GaloisPointDerivations.exists_linear (k := k) (fun (a : r → k) (ξ : F.G → k) => (∀ g h, ξ (g * h) = ξ g + ξ h) ∧ IsCont A ξ ∧
      (∀ v ∈ S.primes, ∀ g ∈ Dec v, ξ g = 0) ∧ (∀ g ∈ inertiaOff F.G (F.prime ⁻¹' regPrimes S ρ T), ξ g = 0) ∧
      ∀ i, u i • ∑ w ∈ Q, ξ (tau w) * theta M b (c i) (e i) (frob w) = a i)
    (fun a => by
      obtain ⟨x, hx⟩ := GaloisPointDerivations.exists_comb Q (fun w => L (frob w)) ((Fintype.linearCombination k fun i => (u i)⁻¹ • a i) ∘ₗ .fst _ _ _) fun y hy => by
        simp [ci _ (GaloisPointDerivations.mem_cobd pl hρ hΓ hb (hc' _) (he' y)
          (fun g ε r => q y g ▸ H y (fun w a b c => hy w ((hQ w).2 ⟨a, b, c⟩)) g ε r) hM bi)]
      obtain ⟨ξ, h1, h2, h3, h4, h5⟩ := GaloisPointDerivations.exists_twist hρ.p_mem Q (fun w h => ((hQ w).1 h).2.1) x fun y hy => by
        simpa [hL] using hx (0, ⟨y, hy⟩)
      refine ⟨ξ, h1, h2, h3, eQ ▸ h4, fun i => eq_inv_smul_iff.1 ?_⟩
      simpa +contextual [hL, h5, Pi.single_apply] using hx (Pi.single i 1, 0))
    fun t a x a' y ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ => ⟨fun g h => by simp [a1, b1]; ring, (a2.const_smul t).add b2,
      fun v hv g hg => by simp [a3 v hv g hg, b3 v hv g hg], fun g hg => by simp [a4 g hg, b4 g hg],
      fun i => by simp [← a5, ← b5, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, mul_smul_comm]⟩
  choose h1 h2 h3 h4 h5 using hξ
  refine ⟨ξ, fun a a' h => funext fun i => by rw [← h5 a, h, h5], fun a => ⟨GaloisPointDerivations.mem_homs (h1 a) (h2 a) fun g hg => ?_, h3 a, h4 a, fun b' hb' i => ?_⟩⟩
  · exact h4 a g (inertiaOff_anti (fun w h => T.prime_mem_primes.1 (h.elim (primes_subset.2 le ·) (·.1))) hg)
  refine (hu i Q _ b' (fun w h => ?_) (h1 a) (h2 a) (h3 a) (eQ ▸ hb')).trans (h5 a i)
  obtain ⟨-, f, r⟩ := (hQ w).1 h
  exact ⟨f, hΓ (frob w) (f.deep.2 ⟨frob_mem w, (frob w).2⟩) ▸ GaloisPointDerivations.block_reg r⟩

theorem sigma_pKer {x : F.G} (m : ↑x ∈ EisensteinLadder.pKer S) : sigma F k x = 0 := by
  obtain ⟨f, e⟩ := S.mem_homs_iff.1 ((VersalityProof.sigma_spec F k).1 S)
  simp [e, EisensteinLadder.toCl_pKer m]

open VersalityProof in
theorem Detects.versal (dt : Detects 𝓕) (pp : ProP S ρ) (hρ : ρ.IsRep A S.set) (pl : Plain ρ) (hF : F.F1) (hS : S.L1)
    (h0 : ∀ v ∈ S.primes, localInv ρ.lin v.place = ⊥ ∧ localInv ρ.dual.lin v.place = ⊥) :
    ∀ᶠ T in 𝓕, S ≤ T → (∀ w ∈ T.primes \ S.primes, (ρ (frob w) - 1).det ≠ 0) →
      IsVersal A T ρ {g | ∃ v ∈ S.primes, g ∈ Dec v} := by
  obtain ⟨hs, sΓ, γ, s1⟩ := sigma_spec F k
  replace hs := hs S
  have Fw w (m : w ∈ S) : Fr ρ {g | ↑g ∈ w.D} ∧ Fr ρ.dual {g | ↑g ∈ w.D} :=
    let ⟨c, l⟩ := exists_conj F w; (h0 _ (S.prime_mem_primes.2 m)).imp (fun a => (fr_iff.1 a).conj c l) fun a => (fr_iff.1 a).conj c l
  have fr w m := (Fw w m).1
  have fr' w m := (fr w m).thick hs
  have r' := thick_rep hs hρ
  have := fin_W hρ; have := fin_W r'
  have fΓ x (h : ∀ g, F.ε g = 1 → ρ g *ᵥ x - x = 0) : x = 0 :=
    let ⟨g, a, e⟩ := (pl.dense hρ).1.meets; eq_zero_of_mulVec_eq_zero a (by simpa [sub_mulVec] using h g e)
  have cb b (h : b ∈ W A S ρ) m (e : ∀ h, F.ε h = 1 → b h = ρ h *ᵥ m - m) : b ∈ (cobd ρ.lin).range := ⟨m, funext fun g => by
    obtain ⟨x, a, c⟩ := on_gamma (fun _ _ => rfl) (mem_W.1 h).1 e g
    rw [a, fΓ x fun g e => by simp [← c g e]]; simp⟩
  have rL := rank_snd hs hρ fr
  have lL := snd_le (A := A) (ρ := ρ) hs
  have bL : (cobd ρ.lin).range ≤ (W A S (thick ρ (sigma F k))).map snd := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, r'.range_cobd_le _ ⟨Sum.elim 0 x, rfl⟩, by ext; simp [snd, thick_vec hs]⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Submodule.finrank_mono bL)
  rw [LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x e => fΓ x fun g _ => congrFun e g), finrank_fintype_fun_eq_card] at hn
  obtain ⟨c₀, mc, ic⟩ := exists_indep _ _ (le_classes ρ _ hn.ge)
  choose c mc ec using mc
  obtain rfl := funext ec
  have rQ := rank_map (W A S ρ) ((W A S (thick ρ (sigma F k))).map snd).mkQ
  rw [Submodule.ker_mkQ, inf_eq_right.2 lL, rank_W hρ fr] at rQ
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show n ≤ selmerCorank A S ρ by omega)
  have hm' : selmerCorank A S (thick ρ (sigma F k)) = n + m + n := by omega
  obtain ⟨b, mb, ib⟩ := exists_indep ((W A S (thick ρ (sigma F k))).map snd) (W A S ρ) (n := m) (by omega)
  obtain ⟨M, hM, MΓ, fM, fM', e⟩ := exists_sum (Fin m) (Fin n) hρ hs
  have := fin_W hM
  have td := tate_eq_dual (A := A) hρ.1 M
  have du := Selmer.finrank_Sel_regular F.odd (IsBalanced.xi F.le S.isLevel) hM (Q := ∅) (w := Empty.elim) ⟨nofun, nofun, nofun⟩ (Set.empty_subset _)
    (fun w a => fr_iff.2 (fM _ (fr w a.1))) fun w a => by rw [td]; exact fr_iff.2 (fM' _ (Fw w a.1.1).2)
  rw [Finset.sum_of_isEmpty, add_zero] at du
  obtain ⟨d, md, id⟩ := exists_indep _ _ ((le_classes M (W A S M) (n := (n + m) ^ 2 + n ^ 2) (le_of_eq_of_le
    (by rw [rank_W hρ fr, rank_W r' fr', hm, hm']; simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; ring) (rank_sum e hρ r' hM))).trans du.le)
  have B := arrow_sum e (fun a => mem_W.1 (mb a)) fun a => mem_W.1 (mc a)
  have mB : (fun g => split ((b · g), (c · g))) ∈ W A S M := mem_W.2 (by simpa only [IsSplitLiftAlong, Pi.zero_apply, zero_smul] using B)
  have H := dt.moves hρ pl pp hF hS hM (fun g m => MΓ g (sigma_pKer m)) (fun g a => MΓ g (sΓ g a)) mB.1 (fun a x h => by
      obtain ⟨y, ey⟩ : ∃ y, y = ∑ j, a (.inl j) • b j + ∑ j, a (.inr (.inr j)) • snd (c j) := ⟨_, rfl⟩
      have mL (a : Fin n → k) : ∑ j, a j • snd (c j) ∈ (W A S (thick ρ (sigma F k))).map snd := Submodule.sum_smul_mem _ _ fun j _ => ⟨_, mc j, rfl⟩
      have my : y ∈ W A S ρ := ey ▸ add_mem (Submodule.sum_smul_mem _ _ fun j _ => mb j) (lL (mL _))
      obtain ⟨u, mu, e₁, e₂⟩ : ∃ u ∈ W A S (thick ρ (sigma F k)), snd u = ∑ j, a (.inr (.inl j)) • snd (c j) ∧ ∀ g, F.ε g = 1 → u g ∘ .inl = ρ g *ᵥ x - x :=
        ⟨_, add_mem (inl_W hs my) (Submodule.sum_smul_mem (t := .univ) _ (fun j => a (.inr (.inl j))) fun j _ => mc j), by ext; simp [snd],
          fun g ε => funext fun i => by rw [← h g ε]; simp [ey, snd, split, glue]; ring⟩
      obtain ⟨x', -, k⟩ := on_gamma (f := (u · ∘ .inl)) (b := snd u) sΓ
        (fun _ _ => by simp only [(mem_W.1 mu).1, Pi.zero_apply, smul_zero, add_zero, thick_vec hs]; rfl) e₂ γ
      have a₂ := congrFun (ic _ (e₁ ▸ cb _ (lL ⟨u, mu, rfl⟩) x' fun g ε => by rw [← k g ε, s1, one_smul]))
      have k := cb y my x fun g ε => funext fun i => by rw [← h g ε]; simp [ey, snd, split, glue, a₂]
      rw [ey] at k
      have a₁ := congrFun (ib _ ((Submodule.add_mem_iff_left _ (mL _)).1 (bL k)))
      simp only [a₁, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at k
      ext (j | j | j); exacts [a₁ j, a₂ j, congrFun (ic _ k) j])
    (c := d) (fun i => by rw [← td]; exact (md i).1) (by rw [← td]; exact id) fun i v m => pair_zero hM B (md i) m fun _ _ => rfl
  filter_upwards [H, dt.deep] with T H hT l reg
  obtain ⟨ξ, inj, H⟩ := H l
  have new w (t : w ∈ T) (s : w ∉ S) : ∃ φ : F.G, ↑φ ∈ w.D ∧ Fr ρ {φ} := by
    obtain ⟨c, l⟩ := exists_conj F w
    exact ⟨_, l _ (frob_mem _), Fr.conj (X := {frob (F.prime w)}) (fun x h => eq_zero_of_mulVec_eq_zero
      (reg _ (Finset.mem_sdiff.2 ⟨T.prime_mem_primes.2 t, mt S.prime_mem_primes.1 s⟩)) (by simp [sub_mulVec, h _ rfl])) c (by rintro _ rfl; rfl)⟩
  obtain ⟨e₁, L₁⟩ := level hρ fr l hT new
  obtain ⟨e₂, L₂⟩ := level r' fr' l hT fun w t s => (new w t s).imp fun _ a => ⟨a.1, a.2.thick hs⟩
  refine ⟨n + m, n, ξ.range, e₁.trans hm, e₂.trans hm', ?_, (LinearMap.finrank_range_of_inj inj).trans (by simp), ?_, ?_⟩ <;>
    rintro _ ⟨a, rfl⟩ <;> obtain ⟨h, van, unr, H⟩ := H a
  · exact h
  · exact fun g ⟨v, m, d⟩ => van v m g d
  intro t₁ t₂
  choose b' hb using fun j => L₁ _ h van (by rw [t₁, hm]) _ (mb j)
  choose c' hc using fun j => L₂ _ h van (by rw [t₂, hm']) _ (mc j)
  have B := arrow_sum e hb hc
  obtain rfl : a = 0 := funext fun i => (H _ ⟨B.1, .pi B.2.1, fun g i =>
    ⟨B.2.2.1 g (i.imp fun w k => ⟨fun s => k.1 (.inl (S.prime_mem_primes.2 s)), k.2⟩) (unr g i), unr g i⟩⟩ i).symm.trans
      (Finset.sum_eq_zero fun v m => pair_zero hM B (md i) m (van v m))
  exact map_zero ξ

theorem far_versal (dt : Detects 𝓕) (pp : ∀ x : F.G, ↑x ∈ EisensteinLadder.pKer S → ρ x = 1) (hρ : ρ.IsRep A S.set) (pl : Plain ρ) (hF : F.F1) (hS : S.L1)
    (h0 : ∀ v ∈ S.primes, localInv ρ.lin v.place = ⊥ ∧ localInv ρ.dual.lin v.place = ⊥) :
    ∀ᶠ T in 𝓕, S ≤ T → (∀ w ∈ T.primes \ S.primes, (ρ (frob w) - 1).det ≠ 0) → IsVersal A T ρ {g | ∃ v ∈ S.primes, g ∈ Dec v} :=
  dt.versal (fun x m g => by rw [map_mul, pp x m, mul_one]) hρ pl hF hS h0

end ArtinAllFields.EF.Sh.RegularPoints
