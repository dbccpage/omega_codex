import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Germs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.FormalGroupPoints
noncomputable section
open Matrix NumberField Filter Topology
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  {𝔾 : Grp k p} {Y : CoverType 𝔾 X.ι X.Φ X.conn} {ev : AuxiliaryCoverData 𝔾}
set_option linter.unusedSectionVars false
namespace TowerGerms
open CMTypeData.TowerAvatar ArtinSoluble.C.Rec.Disc
open ResidueDiscFormalGroup (At Per Den)

theorem productDisc_coordinate_apply (x : n → 𝔾.G) (i c) : (𝔾.ProductDisc n).T x ((ix k n).symm ⟨i, c⟩) = 𝔾.D.T (x i) c :=
  congrArg (fun s : Σ _ : n, _ => 𝔾.D.T (x s.1) s.2) ((ix k n).apply_symm_apply ⟨i, c⟩)

theorem mor_at {R} (i : n) : (𝔾.ProductDisc n).IsMor 𝔾.D R (· i) := fun c a => by simpa only [productDisc_coordinate_apply] using T_mem (D := 𝔾.ProductDisc n) ((ix k n).symm ⟨i, c⟩) a

theorem mor_pi {ι Z : Type} [Fintype ι] {D : Disc p ι Z} {f : Z → n → 𝔾.G} (h : ∀ i, D.IsMor 𝔾.D ⊤ (f · i)) : D.IsMor (𝔾.ProductDisc n) ⊤ f :=
  fun _ => h _ _

theorem mor_plus {ι Z : Type} [Fintype ι] {D : Disc p ι Z} {f g} (h : D.IsMor 𝔾.D ⊤ f) (h' : D.IsMor 𝔾.D ⊤ g) (a : Af k) :
    D.IsMor 𝔾.D ⊤ fun x => f x + a • g x := ((𝔾.add_mor.mono le_top).comp (h.prod (((𝔾.smul_mor a).mono le_top).comp h')) :)

theorem mor_aff (y : n → 𝔾.G) (a : Af k) : (𝔾.ProductDisc n).IsMor (𝔾.ProductDisc n) ⊤ (y + a • ·) :=
  mor_pi fun i => mor_plus (f := fun _ => y i) (fun _ _ => ReciprocityFractions.cmem _) (mor_at i) a

theorem rad_at (x : n → 𝔾.G) (i) : 𝔾.D.rad (x i) ≤ (𝔾.ProductDisc n).rad x := ReciprocityFractions.rad_le.2 ⟨norm_nonneg _, fun c => productDisc_coordinate_apply x i c ▸ ReciprocityFractions.le_rad _ _⟩

variable (X n) in
def Tor : Submodule (Af k) (n → Af k) where
  carrier := zeroAt X.connᶜ
  zero_mem' _ _ _ := rfl
  add_mem' a b i w h := (congrArg₂ (· + ·) (a i w h) (b i w h)).trans (add_zero _)
  smul_mem' c _ a i w h := mul_eq_zero_of_right (c w) (a i w h)

variable [DecidableEq n] [DecidableEq n'] {F F' : (n → Af k) → ℂ_[p]} {G : (n × X.Φ → ℂ) → ℂ} {U : Set (n → Af k)} {r ε : ℝ}

def LatticeWithClosure.Λ (l : LatticeWithClosure X n) : OpenAddSubgroup (Tor X n) := ⟨l.S.toAddSubgroup.comap (Tor X n).subtype.toAddMonoidHom, l.isOpen.preimage continuous_subtype_val⟩

theorem LatticeWithClosure.compact_Λ (l : LatticeWithClosure X n) : IsCompact (l.Λ : Set (Tor X n)) := by
  have : IsClosed (zeroAt (n := n) X.connᶜ) := by
    simp only [zeroAt, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_biInter fun w _ => isClosed_eq ((Ad.continuous_ev w).comp (continuous_apply i)) continuous_const
  exact this.isClosedEmbedding_subtypeVal.isCompact_preimage l.compact

theorem nat_unit {j : ℕ} (h : j ≠ 0) : IsUnit (j : Af k) := by
  rw [← map_natCast (algebraMap k _)]; exact (Nat.cast_ne_zero.2 h).isUnit.map _

theorem contract (𝔾 : Grp k p) : ∃ N : ℕ, ∀ x, 𝔾.D.rad (p ^ (N + 1) • x) ≤ 𝔾.D.rad x ^ 2 := by
  obtain ⟨_ | N, h⟩ := 𝔾.contract
  · simp only [pow_zero, one_smul] at h
    exact ⟨0, fun x => le_trans (by nlinarith [h (p ^ (0 + 1) • x), 𝔾.D.rad_lt (p ^ (0 + 1) • x)]) (sq_nonneg _)⟩
  · exact ⟨N, h⟩

variable (Y n) in
def frame : Frame p (Fin (dim k n)) (n → 𝔾.G) (Tor X n) where
  D := 𝔾.ProductDisc n
  v := .mk' (fun a i => a.1 i • Y.v) fun _ _ => funext fun _ => add_smul _ _ _
  q i := (Y.q (X.ord n i).2).comp (Pi.evalAddMonoidHom _ (X.ord n i).1)
  zeros := Y.zeros n (X.ord n)
  mor y j h := by
    obtain ⟨u, e⟩ := nat_unit (k := k) h
    simp only [← Nat.cast_smul_eq_nsmul (Af k), ← e]
    exact ⟨mor_aff _ _, _, mor_aff (-(u⁻¹.val • y)) u⁻¹.val, by simp [smul_smul]⟩
  homeo j h := by
    obtain ⟨u, e⟩ := nat_unit (k := k) h
    simp only [← Nat.cast_smul_eq_nsmul (Af k), ← e]
    exact (Homeomorph.smul u).isHomeomorph
  rad_zero := le_antisymm (ReciprocityFractions.rad_le.2 ⟨le_rfl, fun _ => (ReciprocityFractions.le_rad (D := 𝔾.D) 0 _).trans 𝔾.rad_zero.le⟩) (norm_nonneg _)
  m := p ^ ((contract 𝔾).choose + 1)
  m_ne := NeZero.ne _
  m_lt := Ad.norm_nat.2 (dvd_pow_self _ (Nat.succ_ne_zero _))
  contract x := ReciprocityFractions.rad_le.2 ⟨sq_nonneg _, fun _ => (ReciprocityFractions.le_rad (D := 𝔾.D) _ _).trans
    (((contract 𝔾).choose_spec _).trans (pow_le_pow_left₀ (norm_nonneg _) (rad_at x _) _))⟩
  Λ := (lv X n 0).Λ
  compact := LatticeWithClosure.compact_Λ _

theorem LatticeWithClosure.pull (l : LatticeWithClosure X n) (h : At X.ι l.L 0 G) (A : Matrix n n' k) :
    (ex X fun z => G (mat X A *ᵥ z)) = fun x => ex X G (A.map (algebraMap k _) *ᵥ x) :=
  funext fun x => ex_eq (((tendsto_mulVec_fl A x).eventually (l.near _)).mono fun y m => by rw [mat_emb, l.val h.per m])

theorem LatticeWithClosure.pull_germ (l : LatticeWithClosure X n) (h : At X.ι l.L 0 G) (A : Matrix n n' k) : Germ X fun x => ex X G (A.map (algebraMap k _) *ᵥ x) := by
  obtain ⟨L, a, t, i⟩ := exists_into A l.level.tors
  have := ResidueDiscFormalGroup.gd X a t
  exact l.pull h A ▸ at_germ t (h.pull (mat X A).mulVecLin i)

def LatticeWithClosure.hom (l : LatticeWithClosure X n) : l.ring →+* germs X n where
  toFun G := ⟨_, at_germ l.level.tors G.2⟩
  map_one' := Subtype.ext <| funext fun _ => ex_eq (by simp)
  map_zero' := Subtype.ext <| funext fun _ => ex_eq (by simp)
  map_mul' a b := Subtype.ext <| funext fun x => ex_eq ((l.near x).mono fun _ m => by simp [l.val (At.per a.2) m, l.val (At.per b.2) m])
  map_add' a b := Subtype.ext <| funext fun x => ex_eq ((l.near x).mono fun _ m => by simp [l.val (At.per a.2) m, l.val (At.per b.2) m])

section
variable (h : IsEv X ev)

variable (n) in
def hom : germs X n →ₐ[ℂ_[p]] (n → 𝔾.G) → ℂ_[p] where
  toFun F := ev n F.1
  map_one' := h.const 1
  map_zero' := h.const 0
  map_mul' a b := h.mul a.2 b.2
  map_add' a b := h.add a.2 b.2
  commutes' := h.const

theorem hom_le (F : germs X n) : (∀ᶠ y in et X n, ‖F.1 y‖ ≤ r) → ∀ x, ‖hom n h F x‖ ≤ r := fun ⟨_, t, z, b⟩ => h.bound F.2 t z b

theorem hom_sub (F F' : germs X n) (b : ∀ᶠ y in et X n, ‖F.1 y - F'.1 y‖ ≤ r) (x) : ‖hom n h F x - hom n h F' x‖ ≤ r := by
  simpa using hom_le h (F - F') b x

theorem hom_zero (F : germs X n) : hom n h F 0 = F.1 0 := by
  have := h.comap F.2 (0 : Matrix n n k) 0
  simp [h.const] at this
  exact this.symm

variable (l : LatticeWithClosure X n)

def LatticeWithClosure.e : l.ring →+* (n → 𝔾.G) → ℂ_[p] := (TowerGerms.hom n h).toRingHom.comp l.hom

theorem LatticeWithClosure.e_zero (G) : l.e h G 0 = X.ι (G.1 0) := (hom_zero h _).trans ((l.val (At.per G.2) (y := 0) (by simp)).trans (by simp))

theorem LatticeWithClosure.e_int (G) : l.e h G ∈ (𝔾.ProductDisc n).int := by
  obtain ⟨c, z, d⟩ := At.ex G.2
  have t := l.level.tors
  refine mem_int.2 ⟨h.mem (l.hom G).2, hom_le h _ ⟨_, ⟨_, t, c, rfl⟩, (zero_tube t).2 z, fun x m => ?_⟩⟩
  obtain ⟨y, i, q⟩ := (Reg.ev ⟨_, t, d.isFn.isReg⟩ t m.1).exists
  exact (congrArg norm q).trans_le (d.isFn.norm_le i)

theorem LatticeWithClosure.e_eq (G) : l.e h G = ev n (X.padicAvatar₂ G.1) := by
  obtain ⟨c, z, d⟩ := At.ex G.2
  have t := l.level.tors
  have r : Reg X _ _ := ⟨_, t, d.isFn.isReg⟩
  exact funext fun x => eq_of_norm_sub_le_zero (hom_sub h (l.hom G) ⟨_, germ_of ⟨_, t, c, rfl⟩ ((zero_tube t).2 z) (r.isNat t).self.limit⟩
    ⟨_, ⟨_, t, c, rfl⟩, (zero_tube t).2 z, fun x m => norm_le_zero_iff.2 (sub_eq_zero.2 (r.avatar_eq_of_mem_tube t m.1).symm)⟩ x)

theorem LatticeWithClosure.e_neg (G) : ∃ G', ∀ x, l.e h G' x = l.e h G (-x) := by
  have e (z) : mat X (-1 : Matrix n n k) *ᵥ z = -z := by ext; simp [mat_apply, Matrix.one_apply]
  refine ⟨⟨_, At.pull G.2 (mat X (-1)).mulVecLin (by simp [e])⟩, fun x => ?_⟩
  refine (congrArg (ev n · x) (l.pull G.2 (-1))).trans ((h.comap (l.hom G).2 _ _).trans (congrArg (l.e h G) ?_))
  ext; simp [Matrix.one_apply]

end

theorem exists_taylor {J : Type} [Fintype J] {G : (J → ℂ) → ℂ} (h : AnalyticAt ℂ G 0) (r : ℕ) :
    ∃ P : MvPolynomial J ℂ, (fun z => G z - P.eval z) =O[𝓝 0] (‖·‖ ^ r) := by
  classical
  obtain ⟨s, h⟩ := h
  refine ⟨∑ m ∈ .range r, ∑ c : Fin m → J, (∏ i, .X (c i)) * .C (s m fun i => Pi.single (c i) 1), (h.isBigO_sub_partialSum_pow r).congr_left fun z => ?_⟩
  rw [zero_add, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
  conv_lhs => rw [pi_eq_sum_univ' z, (s m).map_sum]
  simp [(s m).map_smul_univ]

variable (h : IsUnif X Y ev) (l : LatticeWithClosure X n)

theorem LatticeWithClosure.e_shift (G : l.ring) (a : Tor X n) {y} (m : X.co y - a.1 ∈ l.S) :
    ∃ G' : l.ring, G'.1 0 = G.1 (emb X.Φ y) ∧ ∀ x, l.e h.1 G' x = l.e h.1 G ((frame n Y).v a + x) := by
  obtain ⟨per, c, z, d⟩ : At _ _ _ _ := G.2
  have t := l.level.tors
  have T : X.IsTube _ := ⟨_, t, c, rfl⟩
  rw [← zero_tube t] at z
  have : At X.ι l.L (0 + emb X.Φ y) G.1 := ⟨per, c, by simpa [CMTypeData.co_mem_tube t] using add_conn l.level l.isOpen l.conn z m a.2, d⟩
  refine ⟨⟨_, this.move ResidueDiscFormalGroup.zero_tors⟩, by simp, fun x => Eq.trans (congrArg (ev n · x) (funext fun x => ?_))
    (h.shift T z (Reg.alg_ex ⟨_, t, d.isFn.isReg⟩ t le_rfl).limit a x)⟩
  refine ex_eq ((l.near x).mono fun y' m' => (l.val per (y := y' + y) ?_).trans (by simp))
  rw [add_comm y', map_add, add_sub_add_comm]
  exact add_mem m m'

theorem LatticeWithClosure.e_val (G : l.ring) (a : Tor X n) {y} (m : X.co y - a.1 ∈ l.S) : l.e h.1 G ((frame n Y).v a) = X.ι (G.1 (emb X.Φ y)) := by
  obtain ⟨G', a, b⟩ := l.e_shift h G a m
  rw [← a, ← l.e_zero h.1, b, add_zero]

theorem LatticeWithClosure.e_per (G) (a b : Tor X n) (i : a - b ∈ l.Λ) : l.e h.1 G ((frame n Y).v a) = l.e h.1 G ((frame n Y).v b) := by
  obtain ⟨y, m⟩ := (l.near a.1).exists
  rw [l.e_val h G a m, l.e_val h G b (sub_add_sub_cancel (X.co y) a.1 b.1 ▸ add_mem m i)]

theorem LatticeWithClosure.e_step (G) : (frame n Y).Step (l.e h.1 G) := by
  refine Frame.step _ (mem_hol (l.e_int _ G)) ((IsLocallyConstant.iff_eventually_eq _).2 fun a =>
    ((tendsto_sub_nhds_zero_iff.2 tendsto_id).eventually_mem l.Λ.mem_nhds_zero).mono fun b => l.e_per h G b a) fun a r => ?_
  obtain ⟨G', -, e⟩ := l.e_shift h G a (l.near a.1).exists.choose_spec
  obtain ⟨c, z, d⟩ := At.ex G'.2
  obtain ⟨P, O⟩ := exists_taylor (d.isFn.isReg.analyticAt (c.isAff.isOpen.mem_nhds (c.tube_subset_gen z))) (r + 1)
  have Z (b : n × X.Φ) : ∃ c i, ∀ x, zco X Y x b = c * (frame n Y).q i x := by
    obtain ⟨i, rfl⟩ := (X.ord n).surjective b
    exact ⟨_, i, fun _ => rfl⟩
  choose u i Z using Z
  refine ⟨fun x => P.eval₂ X.ι (zco X Y x) - X.ι (P.eval 0), ?_, Frame.flat _ ((h.taylor l.level.tors c z d.isFn.isReg _ P O).congr_left fun x => ?_)⟩
  · clear O
    induction P using MvPolynomial.induction_on with
    | C => exact ReciprocityFractions.ofEq (zero_mem _) (by ext; simp)
    | add _ _ a b => exact ReciprocityFractions.ofEq (add_mem a b) (by ext; simp; ring)
    | mul_X P b m =>
      refine ReciprocityFractions.ofEq (ReciprocityFractions.lmul (add_mem (ReciprocityFractions.toHol m (frame n Y).zeros.mem) (ReciprocityFractions.cmem (X.ι (P.eval 0)))) (ReciprocityFractions.lmul (ReciprocityFractions.cmem (u b)) (ReciprocityFractions.gen (i b)))) ?_
      ext; simp [Z]
  have A : zco X Y ((frame n Y).v a + x) = zco X Y x := funext fun b => by rw [Z, Z, map_add, (frame n Y).zeros.zero, zero_add]
  simp only [Pi.sub_apply, A, ← sub_eq_zero.1 (O.eq_zero_imp.self_of_nhds (by simp)), ← l.e_zero h.1, ← l.e_eq h.1, e, add_zero]
  ring

theorem hom_val (F : germs X n) (t : X.IsTube U) (z : 0 ∈ U) (lim : X.IsLimit U F') (e : Set.EqOn F.1 F' (U ∩ zeroAt X.conn)) (a : Tor X n) :
    hom n h.1 F ((frame n Y).v a) = F' a.1 := by
  have g := germ_of (t.translate a.1) (t.add_mem z a.2) (lim.translate a.1)
  simp only [add_comm _ a.1] at g
  have := (h.shift t z lim a 0).symm.trans (hom_zero h.1 ⟨_, g⟩)
  simp only [add_zero] at this
  exact (eq_of_norm_sub_le_zero (hom_sub h.1 F ⟨_, germ_of t z lim⟩ ⟨U, t, z, fun x m => by simp [e m]⟩ _)).trans this

theorem le_of_hom (F : germs X n) (b : ∀ a, ‖hom n h.1 F ((frame n Y).v a)‖ ≤ r) : ∀ᶠ y in et X n, ‖F.1 y‖ ≤ r := by
  obtain ⟨U, t, z, lim⟩ := F.2
  obtain ⟨F', lim, e⟩ := t.exists_extension lim
  simp only [hom_val h F t z lim e] at b
  exact ⟨U, t, z, fun x m => (congrArg norm (e m)).trans_le (limit_le t z lim (fun a m => b ⟨a, m⟩) m.1)⟩

theorem near_of_hom (F : germs X n) (b : ∀ x, ‖hom n h.1 F x‖ ≤ 1) (ε0 : 0 < ε) :
    ∀ᶠ N in atTop, ∃ G : (lv X n N).ring, ∀ᶠ y in et X n, ‖F.1 y - ex X G.1 y‖ ≤ ε := by
  obtain ⟨U, t, z, lim⟩ := F.2
  obtain ⟨F', lim, e⟩ := t.exists_extension lim
  exact (limit_at t z lim (fun a m => hom_val h F t z lim e ⟨a, m⟩ ▸ b _) ε0).mono fun N ⟨G, a, b⟩ =>
    ⟨⟨G, a⟩, U, t, z, fun x m => by simpa [e m] using b x m.1⟩

def LatticeWithClosure.lvl : (frame n Y).Lvl (TowerGerms.hom n h.1).range where
  hol := by rintro _ ⟨F, rfl⟩; exact h.mem F.2
  max := by rintro _ ⟨F, rfl⟩ r b; exact hom_le h.1 F (le_of_hom h F b)
  Λ := l.Λ
  compact := l.compact_Λ
  R := Set.range (l.e h.1)
  one := ⟨1, map_one _⟩
  int := Set.forall_mem_range.2 (l.e_int h.1)
  good := Set.forall_mem_range.2 fun G => ⟨⟨l.hom G, rfl⟩, l.e_step h G, l.e_per h G⟩
  flip := Set.forall_mem_range.2 fun G a => by
    obtain ⟨G', -, e⟩ := l.e_shift h G a (l.near a.1).exists.choose_spec
    exact (l.e_neg h.1 G').imp fun _ k => funext fun x => by rw [k, e, sub_eq_add_neg]
  t i := l.e h.1 ⟨_, (ResidueDiscFormalGroup.par X.ι l.L).reg (X.ord n i)⟩
  par i := ⟨⟨_, rfl⟩, by simp [LatticeWithClosure.e_zero, (ResidueDiscFormalGroup.par X.ι l.L).zero]⟩
  span := Set.forall_mem_range.2 fun G => by
    obtain ⟨g, a, e⟩ := (ResidueDiscFormalGroup.par X.ι l.L).span G.2
    let c : l.ring := ⟨_, At.const G.2 (At.le G.2)⟩
    have C : l.e h.1 c = fun _ => l.e h.1 G 0 := (congrArg (ev n) (funext fun x => ex_eq (.of_forall fun _ => l.e_zero h.1 G))).trans (h.const _)
    have : G - c = ∑ i, ⟨_, a (X.ord n i)⟩ * ⟨_, (ResidueDiscFormalGroup.par X.ι l.L).reg (X.ord n i)⟩ := by
      ext z
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      exact (e z).trans ((X.ord n).sum_comp _).symm
    refine ⟨fun i => l.e h.1 ⟨_, a (X.ord n i)⟩, fun _ => ⟨_, rfl⟩, fun x => ?_⟩
    simpa only [map_sub, map_sum, map_mul, C, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply] using congrArg (l.e h.1 · x) this
  existsVanishingOnTorsion j _ := by
    obtain ⟨Δ, a, z, o⟩ := ResidueDiscFormalGroup.exists_fitting (ι := X.ι) (L := l.L) (j • 1) fun _ m => nsmul_mem m j
    refine ⟨_, ⟨⟨Δ, a⟩, rfl⟩, ?_, fun b i u => ?_⟩
    · rw [← Nat.cast_smul_eq_nsmul ℂ, LinearMap.det_smul, Module.finrank_pi, ← Fintype.card_congr (X.ord n)] at z
      simp [LatticeWithClosure.e_zero, z]
    obtain ⟨y, m⟩ := (l.near b.1).exists
    rw [l.e_val h _ b m, map_eq_zero]
    refine o _ (show j • emb X.Φ y ∈ _ from ?_) fun q => u ((l.S.sub_mem_iff_right ((l.mem y).1 q)).1 m)
    rw [← map_nsmul, l.mem, map_nsmul, ← l.S.sub_mem_iff_left (y := j • b.1) i, ← nsmul_sub]
    exact nsmul_mem m j

theorem lvl_approx (f) (m : f ∈ (hom n h.1).range) (i : f ∈ (𝔾.ProductDisc n).int) (ε : ℝ) (ε0 : 0 < ε) :
    ∀ᶠ N in atTop, ∃ g ∈ Set.range ((lv X n N).e h.1), ∀ x, ‖f x - g x‖ ≤ ε := by
  obtain ⟨F, rfl⟩ := m
  exact (near_of_hom h F (mem_int.1 i).2 ε0).mono fun N ⟨G, b⟩ => ⟨_, ⟨G, rfl⟩, hom_sub h.1 F (LatticeWithClosure.hom _ G) b⟩

end TowerGerms
end ArtinSoluble.Z.K.ResidueDiscCover
