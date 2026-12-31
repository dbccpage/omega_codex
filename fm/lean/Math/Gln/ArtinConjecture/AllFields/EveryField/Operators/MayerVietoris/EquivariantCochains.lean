import Gln.ArtinConjecture.AllFields.EveryField.Operators.MayerVietoris.IncreasingLists
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cube
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear.Germs
noncomputable section
open scoped Classical Pointwise
open Function Set
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Op.MayerVietoris₅
open Kron ArtinSoluble.Z.K
variable {Γ L X M : Type} [AddCommGroup M] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

theorem exists_extend {W Z : Set X} (w : IsOpen W) (z : IsOpen Z) {μ : Set X → M} (d : IsDist W μ) (o : ∀ U, IsTest W U → U ⊆ Z → μ U = 0) :
    ∃ ν, IsDist univ ν ∧ (∀ U, IsTest W U → ν U = μ U) ∧ ∀ U, IsTest Z U → ν U = 0 := by
  obtain ⟨m, dm, e⟩ := exists_glue (O := (cond · W Z)) (m := (cond · μ 0)) (Bool.forall_bool.2 ⟨z, w⟩) (Bool.forall_bool.2 ⟨.zero, d⟩)
    (by rintro (_ | _) (_ | _) U a b; exacts [rfl, (o U b a.3).symm, o U a b.3, rfl])
  rw [← union_eq_iUnion] at dm
  obtain ⟨h, dh, k⟩ := Lin.exists_of_germs (O := univ) (fun _ : Unit => W ∪ Z) (fun _ => (1 : ℤ)) (fun _ => m)
    (fun y (_ : Unit) => if y ∈ W ∪ Z then 0 else .id ℤ) (fun _ => w.union z) (fun _ => dm.mono inter_subset_right)
    (fun n => ⟨|n|, fun y _ => by split <;> simp⟩) (fun y _ _ _ m => by rw [if_pos m]; rfl)
    (fun y _ Q a n b => by
      replace b := b ()
      split at b
      · simpa using Q.zsmul_mem (a () ‹_›) n
      · exact (show n = 0 from b) ▸ Q.zero_mem)
    fun y _ => ⟨zmultiplesHom _ (m : Filter.Germ (smallTestSets y) M), by simp⟩
  exact ⟨_, dh 1, fun U t => (k () U t.univ (t.3.trans subset_union_left)).trans (e true U t),
    fun U t => (k () U t.univ (t.3.trans subset_union_right)).trans (e false U t)⟩

variable [Group Γ] [CompleteLattice L] [MulAction Γ L] [MulAction Γ X] [ContinuousConstSMul Γ X] [DistribMulAction Γ M]

structure IsCo (S : Set X) (W : List (Γ × L) → Set X) (x : List (Γ × L) → Set X → M) : Prop where
  dist : ∀ s, IsDist (W s) (x s)
  zero : ∀ s U, IsTest (W s) U → U ⊆ S → x s U = 0
  eqv : ∀ (γ : Γ) s U, IsTest (W s) U → x (s.map (γ • ·)) (γ • U) = γ • x s U

variable {S : Set X} {W W' Z : List (Γ × L) → Set X} {x y : List (Γ × L) → Set X → M}

theorem IsCo.add (h : IsCo S W x) (k : IsCo S W y) : IsCo S W fun s U => x s U + y s U :=
  ⟨fun s => (h.dist s).add (k.dist s), by simp +contextual [h.zero, k.zero], by simp +contextual [h.eqv, k.eqv]⟩

theorem IsCo.formula (h : IsCo S W x) (Φ : (List (Γ × L) → M) → List (Γ × L) → M) (sub : ∀ c c' s, Φ (fun t => c t - c' t) s = Φ c s - Φ c' s)
    (nat : ∀ (φ : M →+ M) c s, φ (Φ c s) = Φ (fun t => φ (c t)) s) (mv : ∀ (γ : Γ) c (s : List (Γ × L)), Φ c (s.map (γ • ·)) = Φ (fun t => c (t.map (γ • ·))) s)
    (null : ∀ c s, (∀ t, W' s ⊆ W t → c t = 0) → Φ c s = 0) : IsCo S W' fun s U => Φ (x · U) s := by
  have eq {c c' s} (e : ∀ t, W' s ⊆ W t → c t = c' t) : Φ c s = Φ c' s := by rw [← sub_eq_zero, ← sub, null _ _ fun t l => sub_eq_zero.2 (e t l)]
  exact ⟨fun s U V a b k => eq_add_of_sub_eq ((sub ..).symm.trans (eq fun t l => sub_eq_of_eq_add (h.dist t U V (a.mono l) (b.mono l) k))),
    fun s U a b => null _ _ fun t l => h.zero t U (a.mono l) b,
    fun γ s U a => (mv ..).trans <| (eq fun t l => h.eqv γ t U (a.mono l)).trans (nat (DistribSMul.toAddMonoidHom M γ) _ s).symm⟩

theorem IsCo.cob {O : Set X} (h : IsCo S (fun _ => O) x) : IsCo S (fun _ => O) fun s U => cob (x · U) s :=
  h.formula ArtinSoluble.Z.K.cob (fun _ _ _ => cob_sub) (fun _ _ _ => map_cob ..) (fun _ _ _ => cob_map ..) fun _ _ k => cob_null fun t _ _ => k t subset_rfl

def Opens (W : List (Γ × L) → Set X) : Prop := ∀ s, IsOpen (W s) ∧ ∀ γ : Γ, MapsTo (γ • ·) (W s) (W (s.map (γ • ·)))

theorem Opens.test (h : Opens W) {s U} (t : IsTest (W s) U) (γ : Γ) : IsTest (W (s.map (γ • ·))) (γ • U) := t.image (.smul γ) ((h s).2 γ)

theorem IsCo.extend (h : IsCo S W x) (O : Set X) (hS : Opens fun _ : List (Γ × L) => S) (hW : Opens W) (hZ : Opens Z) (nil : Z [] = univ)
    (o : ∀ s U, IsTest (W s) U → U ⊆ Z s → x s U = 0) :
    ∃ y, IsCo S (fun _ => O) y ∧ (∀ s U, IsTest (W s) U → y s U = x s U) ∧ ∀ s U, IsTest (Z s) U → y s U = 0 := by
  choose ν d e z using fun s => exists_extend (hW s).1 ((hS s).1.union (hZ s).1) (h.dist s) fun U t l =>
    (h.dist s).mem_of_local (Q := ⊥) t fun y m => (eventually_isTest ((hW s).1.mem_nhds (t.3 m))).mp <| (l m).elim
      (fun k => (eventually_isTest ((hS s).1.mem_nhds k)).mono fun V a b => h.zero s V b a.3)
      fun k => (eventually_isTest ((hZ s).1.mem_nhds k)).mono fun V a b => o s V b a.3
  have zz (s U) (t : IsTest (Z s) U) : frame s • ν (s.map ((frame s)⁻¹ • ·)) ((frame s)⁻¹ • U) = 0 := by
    rw [z _ _ ((hZ.test t _).mono subset_union_right), smul_zero]
  refine ⟨_, ⟨fun s => ?_, fun s U t l => ?_, fun γ s U t => ?_⟩, fun s U t => ?_, zz⟩
  · exact ((d _).image (.smul (frame s)⁻¹) (mapsTo_univ _ _)).map (DistribSMul.toAddMonoidHom M (frame s))
  · rw [z _ _ ((hS.test (s := s) (t.of_sub l) _).mono subset_union_left), smul_zero]
  · by_cases n : s = []
    · have t : IsTest (Z s) U := by rw [n, nil]; exact t.univ
      rw [zz s U t, zz _ _ (hZ.test t γ), smul_zero]
    · simp [frame_smul γ n, mul_smul, comp_def]
  · rw [e _ _ (hW.test t _), h.eqv _ _ _ t, smul_inv_smul]

variable [CovariantClass Γ L (· • ·) (· ≤ ·)] (O : Set X) (A B : L → Set X)

def goodAt (s : List (Γ × L)) : Set X := {y | y ∈ O ∧ Inc s ∧ ∀ v ∈ s, v.2 = ⊥ ∨ y ∈ A v.2 ∧ y ∈ B v.2}

variable (Γ S) in
structure IsSetting : Prop where
  dom : Opens fun _ : List (Γ × L) => O
  off : Opens fun _ : List (Γ × L) => S
  openA : ∀ l, IsOpen (A l)
  openB : ∀ l, IsOpen (B l)
  smulA : ∀ (γ : Γ) l, ∀ y ∈ A l, γ • y ∈ A (γ • l)
  smulB : ∀ (γ : Γ) l, ∀ y ∈ B l, γ • y ∈ B (γ • l)
  anti : Antitone A
  mono : Monotone B
  botA : A ⊥ = O
  topA : A ⊤ = ∅

variable {O A B}

theorem goodAt_anti {s t : List (Γ × L)} (l : t.Sublist s) : goodAt O A B s ⊆ goodAt O A B t :=
  fun _ m => ⟨m.1, m.2.1.sublist l, fun v k => m.2.2 v (l.subset k)⟩

namespace IsSetting
variable (h : IsSetting Γ S O A B) (hx : IsCo S (goodAt O A B) x) (cl : ∀ s U, IsTest (goodAt O A B s) U → cob (x · U) s = 0)
include h hx cl

theorem exists_closed : ∃ ω, IsCo S (fun _ => O) ω ∧ (∀ s U, IsTest O U → cob (ω · U) s = 0) ∧ ∀ s U, IsTest (goodAt O A B s) U → ω s U = x s U := by
  have sb (γ : Γ) : γ • (⊥ : L) = ⊥ := (iso (L := L) γ).map_bot
  let u (v : Γ × L) : Γ × L := (v.1, ⊥)
  have su (γ : Γ) (v) : u (γ • v) = γ • u v := Prod.ext rfl (sb γ).symm
  have up (a b : List (Γ × L)) : goodAt O A B b ⊆ goodAt O A B (a.map u ++ b) := by
    induction a with
    | nil => rfl
    | cons v a ih => exact ih.trans fun y m => ⟨m.1, .cons (fun _ _ => bot_le) m.2.1, List.forall_mem_cons.2 ⟨.inl rfl, m.2.2⟩⟩
  have all (s : List (Γ × L)) : O ⊆ goodAt O A B (s.map u) := fun y m => by simpa using up s [] ⟨m, .nil, by simp⟩
  have null (c : _ → M) (s) (k : ∀ t, goodAt O A B s ⊆ goodAt O A B t → c t = 0) : prism u id c s = 0 :=
    prism_split fun a b l => k _ ((goodAt_anti l).trans (up a b))
  have op : Opens (goodAt (Γ := Γ) O A B) := fun s => ⟨(h.dom s).1.and (isOpen_const.and (by
      simp only [setOf_forall]; exact s.finite_toSet.isOpen_biInter fun v _ => isOpen_const.union ((h.openA _).inter (h.openB _)))),
    fun γ y m => ⟨(h.dom s).2 γ m.1, (inc_smul γ).2 m.2.1, List.forall_mem_map.2 fun v k =>
      (m.2.2 v k).imp (fun e => (congrArg (γ • ·) e).trans (sb γ)) (.imp (h.smulA γ _ y) (h.smulB γ _ y))⟩⟩
  obtain ⟨θ, co, e, -⟩ := (hx.formula (prism u id) (fun _ _ _ => prism_sub ..) (fun _ _ _ => map_prism ..) (fun γ => prism_comm (su γ)) null).extend
    (Z := fun s => {_y | s = []}) O h.off op (fun s => ⟨isOpen_const, fun γ y => List.map_eq_nil_iff.2⟩) (by simp) fun s U t l => by
      rcases U.eq_empty_or_nonempty with rfl | ⟨y, m⟩
      · exact null _ _ fun t _ => (hx.dist t).empty
      · rw [show s = [] from l m]; rfl
  refine ⟨_, co.cob.add (hx.formula (fun c s => c (s.map u)) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by simp [comp_def, su]) fun c s k => k _ (all s)),
    fun s U t => ?_, fun s U t => ?_⟩
  · rw [cob_add]; simpa [cob_map] using cl _ U (t.mono (all s))
  · rw [cob_sublist fun r l => e r U (t.mono (goodAt_anti l)), cob_prism, null _ s fun r l => cl r U (t.mono l)]; simp

theorem exists_susp {g : ℕ} (g0 : g ≠ 0) (z : ∀ s U, IsTest (goodAt O A B s) U → s.length ≠ g ∨ lo s ≠ ⊥ → x s U = 0) (botB : B ⊥ = ∅) :
    ∃ J, IsCo S (fun _ => O) J ∧ (∀ s, s.length ≠ g + 1 → J s = 0) ∧ ∀ s U, IsTest O U → cob (J · U) s = 0 ∧ (U ⊆ S ∪ A (hi s) ∪ B (lo s) → J s U = 0) ∧
      (Inc s → (∀ v ∈ s, v.2 = ⊥ ∨ v.2 = ⊤ ∨ U ⊆ A v.2 ∩ B v.2) → J s U = susp (·.2 = ⊤) (x · U) s) := by
  obtain ⟨ω, co, ωc, ωe⟩ := h.exists_closed hx cl
  have AO (l) : A l ⊆ O := h.botA ▸ h.anti bot_le
  have co' : IsCo S (fun s => A (hi s)) fun s U => ret s.length (ω · U) s := co.formula (fun c s => ret s.length c s) (fun _ _ _ => ret_sub)
    (fun φ _ _ => map_ret φ) (fun γ _ _ => by rw [List.length_map, ret_smul]) fun c s k => ret_null rfl fun t _ _ => k t (AO _)
  obtain ⟨η, ηc, ηe, ηz⟩ := co'.extend (Z := fun s => {_y | s = [] ∨ hi s = ⊤} ∪ B (lo s)) O h.off
    (fun s => ⟨h.openA _, fun γ y m => by beta_reduce; rw [hi_smul]; exact h.smulA γ _ y m⟩)
    (fun s => ⟨isOpen_const.union (h.openB _), fun γ y => by
      beta_reduce; rw [hi_smul, lo_smul]
      exact Or.imp (Or.imp List.map_eq_nil_iff.2 fun e => e.symm ▸ (iso (L := L) γ).map_top) (h.smulB γ _ y)⟩) (by simp) fun s U t l => by
      rcases U.eq_empty_or_nonempty with rfl | ⟨y, m⟩; exact (co'.dist s).empty
      by_cases n : s = []
      · have k : IsTest (goodAt O A B ([] : List (Γ × L))) U := t.mono fun y m => ⟨AO _ m, .nil, by simp⟩
        rw [n]; exact (ωe _ U k).trans (z _ U k (.inl g0.symm))
      replace l : U ⊆ B (lo s) := fun y m => (l m).resolve_left (not_or.2 ⟨n, fun e => by simpa [e, h.topA] using t.3 m⟩)
      refine ret_null rfl fun r i b => ?_
      have k : IsTest (goodAt O A B r) U := t.of_sub fun y m => ⟨AO _ (t.3 m), i, fun v a => .inr ⟨h.anti (b v a).2 (t.3 m), h.mono (b v a).1 (l m)⟩⟩
      exact (ωe r U k).trans (z r U k (.inr fun e => botB.subset (h.mono ((le_iInf₂ fun v a => (b v a).1).trans e.le) (l m))))
  refine ⟨_, ηc.cob.formula (fun c s => (if s.length = g + 1 then (-1 : ℤ) ^ g else 0) • c s) (fun _ _ _ => smul_sub ..) (fun _ _ _ => map_zsmul ..)
    (by simp) fun c s k => by rw [k s subset_rfl, smul_zero], fun s l => by ext; simp [l], fun s U t => ⟨?_, fun l => ?_, fun i gd => ?_⟩⟩
  · rw [cob_congr (c' := fun r => (if s.length - 1 = g + 1 then (-1 : ℤ) ^ g else 0) • cob (η · U) r) fun r _ l => by rw [← l]; rfl, cob_smul]; simp
  · refine smul_eq_zero_of_right _ ((ηc.cob.dist s).mem_of_local (Q := ⊥) t fun y m => (eventually_isTest ((h.dom s).1.mem_nhds (t.3 m))).mp ?_)
    rcases l m with (k | k) | k
    · exact (eventually_isTest ((h.off s).1.mem_nhds k)).mono fun V a b => ηc.cob.zero s V b a.3
    · refine (eventually_isTest ((h.openA _).mem_nhds k)).mono fun V a b => ?_
      rw [cob_congr fun r l _ => ηe r V (a.mono (h.anti (hi_mono l))), ← ret_cob rfl]
      exact ret_null rfl fun r _ _ => ωc r V b
    · exact (eventually_isTest ((h.openB _).mem_nhds k)).mono fun V a _ => cob_null fun r l _ => ηz r V (a.mono fun y m => .inr (h.mono (lo_anti l) m))
  have top {r v} (m : v ∈ r) (e : v.2 = ⊤) : η r U = 0 := ηz r U (t.of_sub fun _ _ => .inl (.inr (top_unique (e.ge.trans (mem_Icc m).2))))
  have good {r} (l : List.Sublist r s) (n : ∀ v ∈ r, ¬ v.2 = ⊤) : IsTest (goodAt O A B r) U :=
    t.of_sub fun y m => ⟨t.3 m, i.sublist l, fun v a => (gd v (l.subset a)).imp_right fun k => k.resolve_left (n v a) m⟩
  have low {r} (k : IsTest (goodAt O A B r) U) (i : Inc r) : η r U = x r U := by
    rw [ηe r U (k.mono fun y m => ?_), ret_inc i, ωe r U k]
    rcases r.eq_nil_or_concat' with rfl | ⟨r, w, rfl⟩
    · simpa [hi, h.botA] using m.1
    · rw [i.hi_concat]; exact (m.2.2 w (by simp)).elim (fun e => by rw [e, h.botA]; exact m.1) And.left
  beta_reduce
  by_cases e : ∃ v ∈ s, v.2 = ⊤
  · have ⟨v, m, vt⟩ := e
    obtain ⟨r, w, rfl⟩ := s.eq_nil_or_concat'.resolve_left (List.ne_nil_of_mem m)
    have wt : w.2 = ⊤ := top_unique (vt.ge.trans ((mem_Icc m).2.trans i.hi_concat.le))
    rw [cob_concat, cob_null fun _ _ _ => top (by simp) wt, zero_add, susp, List.dropLast_concat]
    by_cases n : ∀ v ∈ r, ¬ v.2 = ⊤
    · have k := good (List.sublist_append_left ..) n
      rw [if_pos (And.intro n e), low k (i.sublist (List.sublist_append_left ..))]
      by_cases l : r.length = g
      · simp [l, smul_smul, ← mul_pow]
      · simp [z r U k (.inl l)]
    · rw [if_neg (not_and_of_not_left _ n)]
      push Not at n; obtain ⟨v, m, e⟩ := n; simp [top m e]
  · have k := good (.refl _) fun v m k => e ⟨v, m, k⟩
    rw [cob_sublist fun r l => low (k.mono (goodAt_anti l)) (i.sublist l), cl s U k, smul_zero, susp, if_neg (not_and_of_not_right _ e)]

end ArtinAllFields.EF.Op.MayerVietoris₅.IsSetting
