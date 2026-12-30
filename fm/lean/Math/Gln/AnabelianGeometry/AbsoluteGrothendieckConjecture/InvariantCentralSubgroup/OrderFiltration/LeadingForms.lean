import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.OrderFiltration.TensorSquare

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions TensorProduct
noncomputable section
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Y : Type} {wt : Y → ℕ} {τ : ℕ → G → T l Y}

theorem derivedSubgroup_normal : (Der G).Normal := Subgroup.is_normal_topologicalClosure _

theorem map_mem_derivedSubgroup_of_continuous (φ : G →* G) (hφ : Continuous φ) {g : G} (hg : g ∈ Der G) : φ g ∈ Der G := by
  have h : Der G ≤ (Der G).comap φ := by
    refine Subgroup.topologicalClosure_minimal _ ?_
      ((Subgroup.isClosed_topologicalClosure _).preimage hφ)
    rw [← Subgroup.map_le_iff_le_comap]
    refine le_trans ?_ (Subgroup.le_topologicalClosure _)
    rw [commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  exact h hg

theorem expansion_one_sub_one_mem (h : Tau l wt τ) (n : ℕ) : τ n 1 - 1 ∈ J l wt n := by
  have h1 := h.mul n 1 (one_mem _) 1 (one_mem _)
  refine mem_orderFiltration_of_unipotent_mul l wt (h.uni n 1 (one_mem _)) ?_
  rw [mul_one] at h1
  have h2 := neg_mem h1
  rwa [mul_sub, mul_one, ← neg_sub]

def expansionFiltration (h : Tau l wt τ) (n : ℕ) : Subgroup G where
  carrier := {g : G | g ∈ Der G ∧ τ n g - 1 ∈ J l wt n}
  one_mem' := ⟨one_mem _, expansion_one_sub_one_mem h n⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    have h1 := add_mem (add_mem (h.mul n a ha b hb) (orderFiltration_mul_mem_left l wt (τ n a) hb')) ha'
    convert h1 using 1
    noncomm_ring
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, mem_orderFiltration_of_unipotent_mul l wt (h.uni n a ha) ?_⟩
    have h1 := h.mul n a ha _ (inv_mem ha)
    rw [mul_inv_cancel] at h1
    have h2 := sub_mem (sub_mem (expansion_one_sub_one_mem h n) h1) ha'
    convert h2 using 1
    noncomm_ring

def expansionLeadingForm (wt : Y → ℕ) (τ : ℕ → G → T l Y) (n : ℕ) (g : G) : T l Y :=
  weightedDegreeProj l wt n (τ (n + 1) g - 1)

theorem expansionLeadingForm_mem_homogeneous (n : ℕ) (g : G) : expansionLeadingForm wt τ n g ∈ HomogeneousSubmodule₂ l wt n := weightedDegreeProj_mem_homogeneous l wt n _

theorem expansionLeadingForm_mem_orderFiltration (n : ℕ) (g : G) : expansionLeadingForm wt τ n g ∈ J l wt n :=
  homogeneous_le_orderFiltration l wt n (expansionLeadingForm_mem_homogeneous n g)

theorem expansion_sub_one_mem_of_mem_expansionFiltration (h : Tau l wt τ) {n m : ℕ} (hm : n ≤ m) {g : G} (hg : g ∈ expansionFiltration h n) :
    τ m g - 1 ∈ J l wt n := by
  have h1 := add_mem (h.cmp n m hm g hg.1) hg.2
  rwa [sub_add_sub_cancel] at h1

theorem mem_expansionFiltration_of_sub_one_mem (h : Tau l wt τ) {n m : ℕ} (hm : n ≤ m) {g : G} (hg : g ∈ Der G)
    (h1 : τ m g - 1 ∈ J l wt n) : g ∈ expansionFiltration h n := by
  have h2 := sub_mem h1 (h.cmp n m hm g hg)
  rw [sub_sub_sub_cancel_left] at h2
  exact ⟨hg, h2⟩

theorem fb3_key (h : Tau l wt τ) {n m : ℕ} (hm : n + 1 ≤ m) {g : G} (hg : g ∈ expansionFiltration h n) :
    τ m g - 1 - expansionLeadingForm wt τ n g ∈ J l wt (n + 1) := by
  have h1 := add_mem (h.cmp (n + 1) m hm g hg.1)
    (sub_weightedDegreeProj_mem_succ l wt (expansion_sub_one_mem_of_mem_expansionFiltration h (Nat.le_succ n) hg))
  convert h1 using 1
  rw [expansionLeadingForm]
  abel

theorem expansionLeadingForm_unique (h : Tau l wt τ) {n : ℕ} {g : G} (hg : g ∈ Der G) {e : T l Y}
    (he : e ∈ HomogeneousSubmodule₂ l wt n) (h1 : τ (n + 1) g - 1 - e ∈ J l wt (n + 1)) :
    g ∈ expansionFiltration h n ∧ expansionLeadingForm wt τ n g = e := by
  refine ⟨mem_expansionFiltration_of_sub_one_mem h (Nat.le_succ n) hg ?_, ?_⟩
  · simpa using add_mem (orderFiltration_antitone₂ l wt (Nat.le_succ n) h1) (homogeneous_le_orderFiltration l wt n he)
  · have h2 := weightedDegreeProj_eq_zero_of_mem_succ l wt h1
    rw [map_sub, weightedDegreeProj_of_mem_homogeneous l wt he, sub_eq_zero] at h2
    exact h2

theorem expansionLeadingForm_eq_of_sub_mem (h : Tau l wt τ) {n : ℕ} {g g' : G} (hg : g ∈ expansionFiltration h n) (hg' : g' ∈ Der G)
    (h1 : τ (n + 1) g' - τ (n + 1) g ∈ J l wt (n + 1)) :
    g' ∈ expansionFiltration h n ∧ expansionLeadingForm wt τ n g' = expansionLeadingForm wt τ n g := by
  refine expansionLeadingForm_unique h hg' (expansionLeadingForm_mem_homogeneous n g) ?_
  have h2 := add_mem h1 (fb3_key h le_rfl hg)
  convert h2 using 1
  abel

theorem expansionLeadingForm_mul (h : Tau l wt τ) {n : ℕ} (hn : 1 ≤ n) {a b : G} (ha : a ∈ expansionFiltration h n)
    (hb : b ∈ expansionFiltration h n) : expansionLeadingForm wt τ n (a * b) = expansionLeadingForm wt τ n a + expansionLeadingForm wt τ n b := by
  refine (expansionLeadingForm_unique h (mul_mem ha.1 hb.1) (add_mem (expansionLeadingForm_mem_homogeneous n a) (expansionLeadingForm_mem_homogeneous n b)) ?_).2
  have h1 := orderFiltration_antitone₂ l wt (show n + 1 ≤ n + n by omega)
    (mul_mem_orderFiltration₂ l wt (expansion_sub_one_mem_of_mem_expansionFiltration h (Nat.le_succ n) ha) (expansion_sub_one_mem_of_mem_expansionFiltration h (Nat.le_succ n) hb))
  have h2 := add_mem (add_mem (add_mem (h.mul (n + 1) a ha.1 b hb.1) h1) (fb3_key h le_rfl ha))
    (fb3_key h le_rfl hb)
  convert h2 using 1
  noncomm_ring

theorem expansionLeadingForm_commutator (h : Tau l wt τ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {a b : G}
    (ha : a ∈ expansionFiltration h m) (hb : b ∈ expansionFiltration h n) : a * b * a⁻¹ * b⁻¹ ∈ expansionFiltration h (m + n) ∧
    expansionLeadingForm wt τ (m + n) (a * b * a⁻¹ * b⁻¹) = br (expansionLeadingForm wt τ m a) (expansionLeadingForm wt τ n b) := by
  have hc : a * b * a⁻¹ * b⁻¹ ∈ Der G :=
    mul_mem (mul_mem (mul_mem ha.1 hb.1) (inv_mem ha.1)) (inv_mem hb.1)
  have he : br (expansionLeadingForm wt τ m a) (expansionLeadingForm wt τ n b) ∈ HomogeneousSubmodule₂ l wt (m + n) := by
    have h1 := mul_mem_weightedHomogeneous l wt (expansionLeadingForm_mem_homogeneous (wt := wt) (τ := τ) n b) (expansionLeadingForm_mem_homogeneous (τ := τ) m a)
    rw [Nat.add_comm] at h1
    exact sub_mem (mul_mem_weightedHomogeneous l wt (expansionLeadingForm_mem_homogeneous m a) (expansionLeadingForm_mem_homogeneous n b)) h1
  refine expansionLeadingForm_unique h hc he ?_
  have hba := mul_mem hb.1 ha.1
  refine mem_orderFiltration_of_mul_unipotent l wt (h.uni (m + n + 1) _ hba) ?_
  have h1 := h.mul (m + n + 1) _ hc _ hba
  rw [show a * b * a⁻¹ * b⁻¹ * (b * a) = a * b by group] at h1
  have h2 := h.mul (m + n + 1) a ha.1 b hb.1
  have h3 := h.mul (m + n + 1) b hb.1 a ha.1
  have h4 := bracket_sub_bracket_mem_orderFiltration l wt (expansionLeadingForm_mem_orderFiltration m a) (expansionLeadingForm_mem_orderFiltration n b)
    (fb3_key h (show m + 1 ≤ m + n + 1 by omega) ha) (fb3_key h (show n + 1 ≤ m + n + 1 by omega) hb)
  have h5 := mul_mem_orderFiltration₂ l wt (homogeneous_le_orderFiltration l wt _ he) (h.uni (m + n + 1) _ hba)
  have h6 := sub_mem (add_mem (sub_mem (sub_mem h2 h1) h3) h4) h5
  generalize br (expansionLeadingForm wt τ m a) (expansionLeadingForm wt τ n b) = e at h6 ⊢
  convert h6 using 1
  simp only [br]
  noncomm_ring

theorem expansion_pow_sub_pow_mem (h : Tau l wt τ) (m : ℕ) {g : G} (hg : g ∈ Der G) (k : ℕ) :
    τ m (g ^ k) - τ m g ^ k ∈ J l wt m := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact expansion_one_sub_one_mem h m
  | succ k ih =>
    have h1 := add_mem (h.mul m _ (pow_mem hg k) g hg) (orderFiltration_mul_mem_right l wt ih (τ m g))
    rwa [sub_mul, sub_add_sub_cancel, ← pow_succ, ← pow_succ] at h1

theorem expansionLeadingForm_pow_char (h : Tau l wt τ) {n : ℕ} {g : G} (hg : g ∈ expansionFiltration h n) :
    g ^ l ∈ expansionFiltration h (n * l) ∧ expansionLeadingForm wt τ (n * l) (g ^ l) = expansionLeadingForm wt τ n g ^ l := by
  refine expansionLeadingForm_unique h (pow_mem hg.1 l) (pow_mem_weightedHomogeneous l wt (expansionLeadingForm_mem_homogeneous n g) l) ?_
  have hl : n + 1 ≤ n * l + 1 :=
    Nat.succ_le_succ (Nat.le_mul_of_pos_right n (Fact.out : l.Prime).pos)
  have h1 := pow_sub_pow_mem_orderFiltration l wt (expansionLeadingForm_mem_orderFiltration n g) (fb3_key h hl hg) l
  rw [← pow_char_sub_one_eq_sub_one_pow] at h1
  have h2 := add_mem (expansion_pow_sub_pow_mem h (n * l + 1) hg.1 l) h1
  convert h2 using 1
  abel

theorem noNegativeWeightOfEigenbases_holds₂ (l : ℕ) [Fact l.Prime] : AuxiliaryGroupStatement l := by
  intro G _ _ _ Y wt τ _ h
  refine ⟨expansionFiltration h, expansionLeadingForm wt τ, ?_⟩
  exact {
    one := Subgroup.ext fun g => ⟨fun hg => hg.1, fun hg => ⟨hg, h.uni 1 g hg⟩⟩
    anti := fun n _ g hg =>
      mem_expansionFiltration_of_sub_one_mem h (Nat.le_succ n) hg.1 (orderFiltration_antitone₂ l wt (Nat.le_succ n) hg.2)
    normal := fun n _ => ⟨fun g hg x =>
      (expansionLeadingForm_eq_of_sub_mem h hg (derivedSubgroup_normal.conj_mem g hg.1 x) (h.conj n g hg.1 hg.2 x)).1⟩
    closed := fun n _ => h.closed n
    sep := fun x hx => h.sep x (hx 1 le_rfl).1 fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact mem_orderFiltration_zero l wt _
      · exact (hx n hn).2
    hom := fun n _ g _ => expansionLeadingForm_mem_homogeneous n g
    add := fun n hn g hg g' hg' => expansionLeadingForm_mul h hn hg hg'
    ker := fun n _ g hg => (weightedDegreeProj_eq_zero_iff l wt (expansion_sub_one_mem_of_mem_expansionFiltration h (Nat.le_succ n) hg)).trans
      ⟨fun h1 => ⟨hg.1, h1⟩, fun h1 => h1.2⟩
    conj := fun n _ g hg x =>
      (expansionLeadingForm_eq_of_sub_mem h hg (derivedSubgroup_normal.conj_mem g hg.1 x) (h.conj n g hg.1 hg.2 x)).2
    comm := fun m n hm hn g hg g' hg' => expansionLeadingForm_commutator h hm hn hg hg'
    pow := fun n _ g hg => expansionLeadingForm_pow_char h hg
    prim := fun n hn g hg => by
      obtain ⟨Δ, h1, h2⟩ := h.grp (n + 1)
      exact primitive_leadingForm_of_groupLike l wt hn Δ h1 (h2 g hg.1) (expansionLeadingForm_mem_homogeneous n g) (fb3_key h le_rfl hg)
    char := fun φ hφ n _ g hg => ⟨map_mem_derivedSubgroup_of_continuous φ hφ hg.1, h.char φ hφ n g hg.1 hg.2⟩
    triv := fun φ hφ ht n _ g hg =>
      (expansionLeadingForm_eq_of_sub_mem h hg (map_mem_derivedSubgroup_of_continuous φ hφ hg.1) (h.triv φ hφ ht n g hg.1 hg.2)).2 }

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
