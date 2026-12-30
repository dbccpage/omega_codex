import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasGamma.Part05
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.Y
open PadicSections.GrothendieckTeichmullerTheory.X
section
variable {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (p1 : P1.All) {m : ProfiniteInt₃}
include p1
theorem lp_conj_eq (c g : P) : lp (c * g * c⁻¹) m = c * lp g m * c⁻¹ := by
  obtain ⟨-, -, -, h4, -, -, -, -, h9, -⟩ := p1.zp P P g
  obtain ⟨-, -, -, -, -, -, -, -, h9', -⟩ := p1.zp P P (c * g * c⁻¹)
  rw [h9, h9', h4]
omit p1 in
theorem cl_singleton_le_iff (K : Subgroup P) (hK : IsClosed (K : Set P)) (g : P) : cl {g} ≤ K ↔ g ∈ K :=
  ⟨fun h => h (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure rfl)),
    fun h => Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (by simpa using h)) hK⟩
theorem lp_mem_iff_of_isClosed (hm : P1.IsTwoMulAddOneUnit m) (K : Subgroup P) (hK : IsClosed (K : Set P)) (g : P) :
    lp g m ∈ K ↔ g ∈ K := by
  rw [← cl_singleton_le_iff K hK, ← cl_singleton_le_iff K hK, (p1.uni P m hm).2]
theorem lp_mul_comm_iff (hm : P1.IsTwoMulAddOneUnit m) (c g : P) : lp g m * c = c * lp g m ↔ g * c = c * g := by
  have h := (p1.cl P P).2.2.2.2.1
  have e := (p1.uni P m hm).2 g
  have s : ∀ x : P, x ∈ cl {x} := fun x =>
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure rfl)
  constructor
  · intro k
    exact (h {lp g m} c (by rintro _ rfl; exact k.symm) g (e ▸ s g)).symm
  · intro k
    exact (h {g} c (by rintro _ rfl; exact k.symm) _ (e ▸ s _)).symm
theorem eq_one_of_profinitePow_unit_eq_one (hm : P1.IsTwoMulAddOneUnit m) (g : P) (h : lp g m = 1) : g = 1 := by
  have := (lp_mem_iff_of_isClosed p1 hm ⊥ (by simp) g).1 (by simpa using h)
  simpa using this
theorem exists_coprime_character_lp_eq_pow (hm : P1.IsTwoMulAddOneUnit m) (K : Subgroup P) (hK : IsClosed (K : Set P)) (N : ℕ) (hN : 0 < N) :
    ∃ l : ℕ, l.Coprime N ∧ ∀ χ : P → ProfiniteLoopLemmas.MultiplicativeZMod N, ProfiniteLoopLemmas.IsContinuousHomOn₂ K χ → ∀ g ∈ K, χ (lp g m) = χ g ^ l := by
  obtain ⟨-, -, -, -, -, -, r, -, r2, r3, -, r5, -⟩ := p1.zh
  obtain ⟨k, hk⟩ := hm
  lift N to ℕ+ using hN
  have hu : r N k * r N (lp (zi 1) m) = 1 := by
    rw [← (r3 N _ _).2, ← (p1.zp ProfiniteInt₃ ProfiniteInt₃ k).2.2.2.2.2.2.2.2.1, hk, r2]; simp
  set l := (r N (lp (zi 1) m)).val with hl
  have hc : (l : ZMod N) = r N (lp (zi 1) m) := ZMod.natCast_zmod_val _
  refine ⟨l, (ZMod.isUnit_iff_coprime _ _).1 (by
    rw [hc]; rw [mul_comm] at hu; exact IsUnit.of_mul_eq_one _ hu), ?_⟩
  intro χ hχ g hg
  obtain ⟨n, hn⟩ := (r5 N (lp (zi 1) m * zi (-l))).1 (by rw [(r3 N _ _).1, r2, ← hc]; simp)
  obtain ⟨h1, h2, -, -, -, -, -, h8, h9, -⟩ := p1.zp P P g
  let φ : ProfiniteInt₃ →* P := MonoidHom.mk' (zp g) h2
  let ψ : K →* ProfiniteLoopLemmas.MultiplicativeZMod N := MonoidHom.mk' (fun x => χ x) fun a b => hχ.1 _ a.2 _ b.2
  have hz : zp g n ∈ K := (cl_singleton_le_iff K hK g).2 hg (by
    have : zp g n ∈ Set.range (zp g) := ⟨n, rfl⟩
    rwa [h8] at this)
  have e : lp g m = zp g n ^ (N : ℕ) * g ^ l := by
    have : zp g (n ^ (N : ℕ)) = zp g n ^ (N : ℕ) := map_pow φ n N
    rw [← this, ← hn, h2, h1, ← h9]; simp
  have : χ (lp g m) = ψ (⟨_, hz⟩ ^ (N : ℕ) * ⟨g, hg⟩ ^ l) := by rw [e]; rfl
  rw [this, map_mul, map_pow, map_pow]
  have z : ∀ x : ProfiniteLoopLemmas.MultiplicativeZMod N, x ^ (N : ℕ) = 1 := fun x => by
    have := pow_card_eq_one' (x := x)
    simpa using this
  rw [z, one_mul]; rfl
end
theorem isTwist_conj₂ (on : TwistsAndCuspLoopsSingleClass) {I : Type} [Finite I] {A : Set I} {a : M I} {t c : G (M I)}
    (h : IsClusterTwist A a t) (hc : c ∈ ProfiniteFundamentalGroup a) : IsClusterTwist A a (c * t * c⁻¹) := by
  obtain ⟨g, -, hg⟩ := (on I).1 A a
  obtain ⟨d, hd, rfl⟩ := (hg t).1 h
  exact (hg _).2 ⟨c * d, mul_mem hc hd, by group⟩
private theorem lp3 (p1 : P1.All) {A B C : Type} (g : G (M A) × G (M B) × G (M C)) (m : ProfiniteInt₃) :
    lp g m = (lp g.1 m, lp g.2.1 m, lp g.2.2 m) := by
  have h1 := ((p1.zp _ _ g).2.2.1 (ContinuousMonoidHom.fst _ _) m).2
  have h2 := ((p1.zp _ _ g).2.2.1
    ((ContinuousMonoidHom.fst _ _).comp (ContinuousMonoidHom.snd _ _)) m).2
  have h3 := ((p1.zp _ _ g).2.2.1
    ((ContinuousMonoidHom.snd _ _).comp (ContinuousMonoidHom.snd _ _)) m).2
  exact Prod.ext h1 (Prod.ext h2 h3)
section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {y : K × K} (a : SurfaceSideData D ι y)
private theorem mTh (u g : D.GG) : g ∈ a.SubgroupOfMeridian u ↔ g ∈ a.H ∧ u.2.1 * g.2.1 = g.2.1 * u.2.1 := by
  simp [SurfaceSideData.SubgroupOfMeridian, Subgroup.mem_prod, Subgroup.mem_centralizer_iff]
private theorem mPq (g : D.GG) : g ∈ a.AuxiliaryProductSubgroup ↔ g.1 = 1 ∧ g.2.1 = 1 ∧ g.2.2 ∈ ForgetKernel .some (a.f2 a.b) := by
  simp only [SurfaceSideData.AuxiliaryProductSubgroup, Subgroup.mem_prod, Subgroup.mem_bot, ForgetKernel]
private theorem mH {g : D.GG} (h : g ∈ a.H) : g.2.2 ∈ ProfiniteFundamentalGroup (a.f2 a.b) := by
  obtain ⟨p, hp, rfl⟩ := h
  exact mem_Pi.2 (P.map a.f2 (mem_Pi.1 hp))
private theorem isConjugateIn_iff_isClusterTwist (lb : BaseFacts) {θ ρ rt w u c r t} (T : a.Top θ ρ rt w u c r t) (j) (z : D.GG) :
    ProfiniteLoopLemmas.IsConjugateIn a.AuxiliaryProductSubgroup z (w j) ↔ z.1 = 1 ∧ z.2.1 = 1 ∧ IsClusterTwist {none, some j} (a.f2 a.b) z.2.2 := by
  have hw : w j ∈ a.AuxiliaryProductSubgroup := by
    rw [T.base.fr.1]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨j, rfl⟩)
  obtain ⟨w1, w2, -⟩ := (mPq a _).1 hw
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨by simp [w1], by simp [w2], isTwist_conj₂ lb.b.on (T.tw j) ((mPq a _).1 hp).2.2.1⟩
  · rintro ⟨z1, z2, z3⟩
    obtain ⟨k, hk, e⟩ := ((lb.p3.cu _ (a.f2 a.b) none (some (some j)) (by simp)).1 _ (T.tw j)).2.1 _ z3
    rw [← ((lb.p3.on _ (a.f2 a.b) (a.f2 a.b)).2 _ .some).2 none (by
      ext o; cases o <;> simp)] at hk
    exact ⟨(1, 1, k), (mPq a _).2 ⟨rfl, rfl, hk⟩,
      Prod.ext (by simp [z1, w1]) (Prod.ext (by simp [z2, w2]) e)⟩
end
theorem c5a_of_pm_eh_hs_a4 (pm : AssemblyPremises) (heh : AssemblyAuxiliaryFirst) (hs : HS) (ha4 : ProfiniteLoopLemmas.A4) : AssemblyAuxiliaryThird := by
  intro m B K L _ _ _ s D y a a' hy θ ρ rt w u c r t rt' w' u' c' r' t' T T' ⟨g, hg, hu⟩ hc
  have _ := hs
  have p1 := pm.lib.p1
  obtain ⟨hm, -, -, R⟩ := heh m B K L s D y a a' hy
  have xk := (pm.xk m B K L s D y a a' hy).1
  obtain ⟨ε, hε⟩ : ∃ ε : D.GG →ₜ* D.GG, ee s.E = ε :=
    ⟨(s.E _).prodMap ((s.E _).prodMap (s.E _)), rfl⟩
  have l2 : ∀ x : D.GG, (lp x m).2.1 = lp x.2.1 m := fun x => by rw [lp3 p1]
  have hu2 : s.E _ u.2.1 = g.2.1 * lp u'.2.1 m * g.2.1⁻¹ := by
    rw [← l2]; exact congrArg (·.2.1) hu
  have eT : ∀ x ∈ a.SubgroupOfMeridian u, g⁻¹ * ee s.E x * g ∈ a'.SubgroupOfMeridian u' := by
    intro x hx
    obtain ⟨x1, x2⟩ := (mTh a _ _).1 hx
    have : ee s.E x ∈ (a'.H : Set D.GG) := xk ▸ ⟨x, x1, rfl⟩
    refine (mTh a' _ _).2 ⟨mul_mem (mul_mem (inv_mem hg) this) hg, (lp_mul_comm_iff p1 hm _ _).1 ?_⟩
    have k := congrArg (s.E _) x2
    rw [map_mul, map_mul, hu2] at k
    change _ * (g.2.1⁻¹ * s.E _ x.2.1 * g.2.1) = (g.2.1⁻¹ * s.E _ x.2.1 * g.2.1) * _
    calc _ = g.2.1⁻¹ * (g.2.1 * lp u'.2.1 m * g.2.1⁻¹ * s.E _ x.2.1) * g.2.1 := by group
      _ = _ := by rw [k]; group
  have eZ : ∀ j z, ProfiniteLoopLemmas.SubgroupGeneratorCondition a.AuxiliaryProductSubgroup (a.SubgroupOfMeridian u) w j z →
      ∃ z', ProfiniteLoopLemmas.SubgroupGeneratorCondition a'.AuxiliaryProductSubgroup (a'.SubgroupOfMeridian u') w' j z' ∧ g⁻¹ * ee s.E z * g = lp z' m := by
    intro j z ⟨z0, hz⟩
    obtain ⟨z1, z2, z3⟩ := (isConjugateIn_iff_isClusterTwist a pm.lib T j z).1 hz
    obtain ⟨z', e⟩ := (p1.uni D.GG m hm).1.2 (g⁻¹ * ee s.E z * g)
    have e : lp z' m = _ := e
    refine ⟨z', ⟨(lp_mem_iff_of_isClosed p1 hm _ T'.base.cT _).1 (e ▸ eT z z0), (isConjugateIn_iff_isClusterTwist a' pm.lib T' j z').2 ?_⟩, e.symm⟩
    rw [lp3 p1] at e
    have e1 : lp z'.1 m = g.1⁻¹ * s.E _ z.1 * g.1 := congrArg (·.1) e
    have e2 : lp z'.2.1 m = g.2.1⁻¹ * s.E _ z.2.1 * g.2.1 := congrArg (·.2.1) e
    have e3 : lp z'.2.2 m = g.2.2⁻¹ * s.E _ z.2.2 * g.2.2 := congrArg (·.2.2) e
    refine ⟨eq_one_of_profinitePow_unit_eq_one p1 hm _ (by simp [e1, z1]), eq_one_of_profinitePow_unit_eq_one p1 hm _ (by simp [e2, z2]), ?_⟩
    have := R.tw _ _ (g.2.2 * z'.2.2 * g.2.2⁻¹) z3 (by rw [lp_conj_eq p1, e3]; group)
    have := isTwist_conj₂ pm.lib.b.on this (inv_mem (mH a' hg))
    simpa [mul_assoc] using this
  choose rs hrs using fun i => eZ _ _ (T.ro i).1
  obtain ⟨π, v, κ, sp⟩ := T'.spl
  intro i
  obtain ⟨i', k, hk, e⟩ := ha4 (ProfiniteGrp.of D.GG) (ProfiniteGrp.of D.GG) (ProfiniteGrp.of (G (M (Option D.S))))
    ProfiniteInt₃ D.Pl D.S (Fin (s.d + 1)) a'.AuxiliaryProductSubgroup (a'.SubgroupOfMeridian u') _ w' D.j0 u' c' r' rs _ π v κ (a.SubgroupOfMeridian u) u c r _
    (fun x : D.GG => g⁻¹ * ee s.E x * g) (fun x : D.GG => lp x m) T'.base sp T'.rel (fun i => (T'.ro i).1) T.rel
    (by rw [hε]; exact ((continuous_const.mul ε.continuous).mul continuous_const).continuousOn) eT
    (fun (x : D.GG) _ (z : D.GG) _ => by
      change g⁻¹ * ee s.E (x * z) * g = g⁻¹ * ee s.E x * g * (g⁻¹ * ee s.E z * g)
      rw [hε, map_mul]; group)
    (fun x hx => (lp_mem_iff_of_isClosed p1 hm _ T'.base.cT _).2 hx) (exists_coprime_character_lp_eq_pow p1 hm _ T'.base.cT)
    ⟨(1 : D.GG), one_mem _, by
      change g⁻¹ * ee s.E u * g = 1 * lp u' m * 1⁻¹
      rw [hu]; group⟩
    (fun x => by
      obtain ⟨n, hn, en⟩ := T.cu x
      obtain ⟨n', hn', en'⟩ := T'.cu x
      obtain ⟨h, hh, h1, h2⟩ := hc x n n' hn hn'
      change h.2.1 * s.E _ n.2.1 * h.2.1⁻¹ = _ at h2
      rw [en, en', hu2] at h2
      refine ⟨(1 : D.GG), one_mem _, ((h * g)⁻¹ : D.GG), inv_mem ((mTh a' _ _).2
        ⟨mul_mem hh hg, (lp_mul_comm_iff p1 hm _ _).1 ?_⟩), ?_⟩
      · change _ * (h.2.1 * g.2.1) = (h.2.1 * g.2.1) * _
        conv_lhs => rw [← h2]
        group
      · change g⁻¹ * ee s.E (c x) * g = (h * g)⁻¹ * (lp (c' x) m * 1) * (h * g)⁻¹⁻¹
        rw [← h1]; group)
    (fun z ⟨j, hj, hz⟩ => ⟨j, hj, eZ j z hz⟩) hrs i
  obtain ⟨k, hk, e⟩ : ∃ k : D.GG, k ∈ a'.SubgroupOfMeridian u' ∧ rs i = k * r' i' * k⁻¹ := ⟨k, hk, e⟩
  obtain ⟨k1, k2⟩ := (mTh a' _ _).1 hk
  have e' := (hrs i).2
  rw [e, lp_conj_eq p1] at e'
  refine ⟨i', (g * k)⁻¹, inv_mem (mul_mem hg k1), ?_, ?_⟩
  · calc _ = k⁻¹ * (g⁻¹ * ee s.E (r i) * g) * k := by group
      _ = _ := by rw [e']; group
  · change (g.2.1 * k.2.1)⁻¹ * s.E _ u.2.1 * (g.2.1 * k.2.1)⁻¹⁻¹ = _
    have := (lp_mul_comm_iff p1 hm _ _).2 k2
    calc _ = k.2.1⁻¹ * (lp u'.2.1 m * k.2.1) := by rw [hu2]; group
      _ = _ := by rw [this]; group
end PadicSections.GrothendieckTeichmullerTheory.Y
end
