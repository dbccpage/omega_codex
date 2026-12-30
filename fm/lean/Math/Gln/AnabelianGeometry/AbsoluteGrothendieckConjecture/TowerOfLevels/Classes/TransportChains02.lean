import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.VisibleTransport.AutomorphismExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.Clusters02

namespace AbsoluteGrothendieck.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
open Classical AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]

theorem cl_rec {α : ℕ → Type} (i : ℕ) (ne : ∀ l, Nonempty (α l)) (a : α i) (R : ∀ l, α l → α (l + 1) → Prop)
    (h : ∀ l x, ∃ y, R l x y) : ∃ c : ∀ l, α l, c i = a ∧ ∀ l, i ≤ l → R l (c l) (c (l + 1)) := by
  choose nx hnx using h
  refine ⟨fun l => Nat.rec (motive := α) (if h : i = 0 then cast (congrArg α h) a else Classical.choice (ne 0))
    (fun l x => if h : i = l + 1 then cast (congrArg α h) a else nx l x) l, ?_, fun l hl => ?_⟩
  · cases i with
    | zero => exact dif_pos rfl
    | succ k => exact dif_pos rfl
  · have h : ¬ i = l + 1 := by omega
    simp only [dif_neg h]
    exact hnx _ _

theorem cl_eqv_symm {X : Ctx p} {M : L0.Mod X} (z : Pt M) {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨0 - a, by rw [cl_beta_sub, cl_beta_zero]; ring⟩

theorem cl_eqv_trans {X : Ctx p} {M : L0.Mod X} (z : Pt M) {x y w : z.G.CC} (h : Eqv z.β x y) (h' : Eqv z.β y w) :
    Eqv z.β x w := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [cl_beta_add]; ring⟩

variable {X : Ctx p} {A : Arith X} (Φ : Fam A)

theorem cl_sym (hI : In p) (l : ℕ) {v : X.F} (hv : v ∈ Φ.V 0) (t : ℕ) : ∃ y : Sym (Φ.M l) (Φ.M l), y.Conj v ∧
    y.Lat (Φ.zt t l) (Φ.zt t l) (Φ.N l (SemidirectProduct.inl v)) := by
  have he := (inl_mem_E0_iff_mem_levelSubgroup_zero₂ Φ.toSc v).2 hv
  have he' := (inl_mem_E0_iff_mem_levelSubgroup_zero₂ Φ.toSc v⁻¹).2 (inv_mem hv)
  obtain ⟨y, hy⟩ := (hI.pair.2 X (Φ.M l)).1 v (Φ.full l) fun w =>
    ⟨fun hw => by simpa only [cj_inl_eq_conj₂] using (Φ.N_eq l _ he w hw).1, fun hw => by
      have := (Φ.N_eq l _ he' _ hw).1
      rw [cj_inl_eq_conj₂] at this
      simpa [mul_assoc] using this⟩
  exact ⟨y, hy, sym_lat_levelMatrix₂ Φ.toAp t l he y hy.1 fun w hw => (hy.2 w hw).trans (cj_inl_eq_conj₂ v w).symm⟩

theorem cl_chain (hI : In p) (i : ℕ) {v : X.F} (hv : v ∈ Φ.V i) (t : ℕ) (δ : (Φ.z i).G.De) :
    ∃ c : ∀ l, Tr (Φ.zt t l) (Φ.zt t l), (∀ l, (c l).y.Conj v ∧ (c l).N = Φ.N l (SemidirectProduct.inl v)) ∧
      (∀ x, (c i).γ x = δ.1 x) ∧ (∀ x : (Φ.zt t i).G.CC, (c i).map x =
        (show (Φ.zt t i).G.De from δ).1 x + (Φ.zt t i).β ((Φ.M i).ab v)) ∧
      ∀ l, i ≤ l → (Φ.st t l).Compat (Φ.st t l) (c l) (c (l + 1)) := by
  have hv0 : v ∈ Φ.V 0 := levelSubgroup_le_zero₇ Φ.toSc i hv
  have he := (inl_mem_E0_iff_mem_levelSubgroup_zero₂ Φ.toSc v).2 hv0
  obtain ⟨T0, b1, b2, b3, b4⟩ := ((hI.pair.2 X (Φ.M i)).2.2 (Φ.zt t i)).1 v hv δ
  obtain ⟨c, c1, c2⟩ := cl_rec
    (α := fun l => {T : Tr (Φ.zt t l) (Φ.zt t l) // T.y.Conj v ∧ T.N = Φ.N l (SemidirectProduct.inl v)}) i
    (fun l => by
      obtain ⟨y, y1, y2⟩ := cl_sym Φ hI l hv0 t
      obtain ⟨T, t1, t2⟩ := hI.pair.1 X X _ _ _ _ y _ y2
      exact ⟨⟨T, t1 ▸ y1, t2⟩⟩)
    ⟨T0, b1, b2.trans (levelMatrix_inl_eq_one₆ Φ.toSc i hv).symm⟩
    (fun l T T' => (Φ.st t l).Compat (Φ.st t l) T.1 T'.1)
    (fun l T => by
      obtain ⟨y, y1, y2⟩ := cl_sym Φ hI (l + 1) hv0 t
      obtain ⟨T', t1, t2, t3⟩ := (((hI.pair.2 X (Φ.M l)).2.2 (Φ.zt t l)).2 _ _ _ _ _ _ (Φ.st t l) (Φ.st t l)).1
        T.1 y _ (y1.1.trans T.2.1.1.symm)
        (fun w hw => (y1.2 w hw).trans (T.2.1.2 w (levelSubgroup_succ_le₄ Φ.toSc l hw)).symm) y2 (Φ.N_blk l _ he)
      exact ⟨⟨T', t1 ▸ y1, t2⟩, t3⟩)
  refine ⟨fun l => (c l).1, fun l => (c l).2, ?_, ?_, c2⟩
  · simp only [c1]; exact b3
  · simp only [c1]; exact b4

end
end AbsoluteGrothendieck.LevelTower.Cl
