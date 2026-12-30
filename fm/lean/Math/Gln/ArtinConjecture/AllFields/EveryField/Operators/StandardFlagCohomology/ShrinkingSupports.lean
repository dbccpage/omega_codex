import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.ClosedSupportChains
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear.Global
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Set
namespace ArtinAllFields.EF.Op.StandardFlagCohomology
open Kron (IsTest IsDist Site)
open ArtinSoluble.Z.K (cob cob_map cob_congr cob_sub cob_add cob_mul)
open Kron.Lin (cob_eq_zero)
variable {R G V X : Type} [CommRing R] [Group G] [MulAction G V] [MulAction G X] [TopologicalSpace X] {c h k : List V → Set X → R} {n : ℕ}

structure To (S S' : Site V X R) : Prop where
  allowed : ∀ s, S'.allowed s → S.allowed s
  dom : S'.dom ⊆ S.dom
  supp : ∀ s, S.supp s ⊆ S'.supp s
  sym : S'.sym ⊆ S.sym

section
variable {S S' : Site V X R} (t : To S S')
include t
theorem To.cochain (h : S.IsCochain c) : S'.IsCochain c := ⟨h.nil, fun s a => (h.dist s (t.1 s a)).mono t.2,
  fun s U a u d => h.supp s U (t.1 s a) (u.mono t.2) (d.mono_right (t.3 s)), fun g m s U a u => h.sym g (t.4 m) s U (t.1 s a) (u.mono t.2)⟩
theorem To.cocycle (h : S.IsCocycle n c) : S'.IsCocycle n c := ⟨t.cochain h.1, h.deg, fun s U a u => h.closed s U (t.1 s a) (u.mono t.2)⟩
theorem To.exact : S.IsExact c → S'.IsExact c := .imp fun _ h => ⟨t.cochain h.1, fun s U a u => h.2 s U (t.1 s a) (u.mono t.2)⟩
omit t

theorem cochain_sub (a : S.IsCochain h) (b : S.IsCochain k) : S.IsCochain fun s U => h s U - k s U :=
  ⟨by ext; simp [a.nil, b.nil], fun s l => (a.dist s l).sub (b.dist s l), fun s U l u d => by simp [a.supp s U l u d, b.supp s U l u d],
    fun g m s U l u => by rw [mul_sub, a.sym g m s U l u, b.sym g m s U l u]⟩

theorem exact_zero (z : ∀ s U, S.allowed s → IsTest S.dom U → c s U = 0) : S.IsExact c :=
  ⟨fun _ _ => 0, ⟨rfl, fun _ _ => .zero, by simp, by simp⟩, by simpa using z⟩

theorem exact_sub : S.IsExact h → S.IsExact k → S.IsExact (h - k) := fun ⟨_, a, e⟩ ⟨_, b, f⟩ =>
  ⟨_, cochain_sub a b, fun s U l u => by simp [cob_sub, e s U l u, f s U l u]⟩

def len (n : ℕ) (c : List V → Set X → R) (s : List V) (U : Set X) : R := if s.length = n then c s U else 0

theorem cochain_len (a : S.IsCochain h) (n) : S.IsCochain (len n h) :=
  ⟨by ext; simp [len, a.nil], fun s l U W u w d => by simp [len, a.dist s l U W u w d, ite_add_zero], fun s U l u d => by simp [len, a.supp s U l u d],
    fun g m s U l u => by simp [len, a.sym g m s U l u]⟩

theorem cob_len (s U) : cob (len n h · U) s = if s.length = n + 1 then cob (h · U) s else 0 := by
  split_ifs
  exacts [cob_congr fun _ _ _ => if_pos (by omega), cob_eq_zero fun _ _ _ => if_neg (by omega)]
end

variable [T2Space X] [ContinuousConstSMul G X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

theorem flabby {O W : Set X} (o : IsOpen O) (w : IsOpen W) {m : Set X → R} (d : IsDist O m) (z : ∀ U, IsTest O U → U ⊆ W → m U = 0) :
    ∃ m', IsDist univ m' ∧ (∀ U, IsTest O U → m' U = m U) ∧ ∀ U, IsTest W U → m' U = 0 := by
  obtain ⟨h, a, b⟩ := Kron.Lin.exists_of_germs (O := univ) (K := Unit) (cond · O W) (fun _ => (1 : ℤ)) (cond · m 0)
    (fun y _ => if ∃ i, y ∈ cond i O W then 0 else .id _) (Bool.rec w o) (Bool.rec .zero (d.mono inter_subset_right))
    (fun n => ⟨|n|, fun y _ => by split_ifs <;> simp⟩) (fun y _ _ i h => by rw [if_pos ⟨i, h⟩]; rfl)
    (fun y _ Q h n k => by
      specialize k ()
      split_ifs at k with e
      · simpa using Q.zsmul_mem (e.elim h) n
      · rw [show n = 0 from k]; exact Q.zero_mem) fun y _ => by
      by_cases h : y ∈ O
      · refine ⟨zmultiplesHom _ ↑m, Bool.rec (fun k => ?_) (by simp)⟩
        rw [zmultiplesHom_apply, one_smul]
        exact Kron.Lin.gm_eq ((o.inter w).mem_nhds ⟨h, k⟩) fun U u => z U (u.mono inter_subset_left) (u.3.trans inter_subset_right)
      · exact ⟨0, by simp [h]⟩
  exact ⟨_, a 1, fun U u => b true U u.univ u.3, fun U u => b false U u.univ u.3⟩

variable (G V X) in
structure Area where
  H : Subgroup G
  vx : SubMulAction H V
  O : SubMulAction H X

namespace Area
variable (A B : Area G V X) (Z Z' : List V → Set X) (χ : G →* R)

def site : Site V X R := ⟨fun s => ∀ v ∈ s, v ∈ A.vx, A.O, Z, (fun γ : G => ((γ • ·), (γ • ·), χ γ)) '' A.H⟩

structure Ok : Prop where
  free : ∀ (γ : G) (v : V), γ • v = v → γ = 1
  mono : ∀ ⦃s t⦄, s ⊆ t → Z s ⊆ Z t
  inv : ∀ (γ : G) (s : List V) y, γ • y ∈ Z (s.map (γ • ·)) ↔ y ∈ Z s
  isOpen : IsOpen (A.O : Set X)
  closed : ∀ s, IsOpen (A.O \ Z s)

structure Cut : Prop where
  ok : A.Ok Z
  isOpen : IsOpen (B.O : Set X)
  le : To (A.site Z χ) (B.site Z χ)
  disj : ∀ s : List V, (∀ v ∈ s, v ∈ B.vx) → Disjoint (B.O : Set X) (Z' s)
  trans : ∀ s ≠ [], (∀ v ∈ s, v ∈ A.vx) → ∀ y ∈ A.O, y ∈ Z s → y ∉ Z' s → ∃ γ ∈ A.H, (∀ v ∈ s, γ • v ∈ B.vx) ∧ γ • y ∈ B.O
  stab : ∀ s ≠ [], (∀ v ∈ s, v ∈ B.vx) → ∀ y ∈ B.O, y ∈ Z s → ∀ γ ∈ A.H, (∀ v ∈ s, γ • v ∈ B.vx) → γ ∈ B.H

variable {A B Z Z' χ}

theorem test {γ} (m : γ ∈ A.H) {U : Set X} (u : IsTest A.O U) : IsTest A.O ((γ • ·) '' U) := u.image (.smul γ) fun _ => A.O.smul_mem ⟨γ, m⟩

theorem Ok.cob (ok : A.Ok Z) (a : (A.site Z χ).IsCochain h) : (A.site Z χ).IsCochain fun s U => cob (h · U) s :=
  ⟨rfl, fun s l => .cob fun t k => a.dist t fun v m => l v (k m),
    fun s U l u d => cob_eq_zero fun t k _ => a.supp t U (fun v m => l v (k m)) u (d.mono_right (ok.mono k)),
    fun g m s U l u => by rw [cob_map, ← cob_mul]; exact cob_congr fun t k _ => a.sym g m t U (fun v m => l v (k m)) u⟩

def Ok.supp (ok : A.Ok Z) : Supp A.H A.vx A.O where
  Z s := Subtype.val ⁻¹' Z (s.map Subtype.val)
  free γ v h := Subtype.ext (ok.free γ v (congrArg Subtype.val h))
  mono _ _ h _ m := ok.mono (List.map_subset _ h) m
  inv γ s y := .trans (by simp only [List.map_map]; rfl) (ok.inv γ _ y)
  closed s := ⟨by convert (ok.closed (s.map Subtype.val)).preimage (continuous_subtype_val (p := (· ∈ A.O))); ext y; exact (and_iff_right y.2).symm⟩

theorem Ok.exact (ok : A.Ok Z) (hc : (A.site Z χ).IsCocycle n c) (ex : ∀ c', (c' = fun s U => c (s.map Subtype.val) (Subtype.val '' U)) →
    (ok.supp.site (χ.comp A.H.subtype)).IsCocycle n c' → (ok.supp.site (χ.comp A.H.subtype)).IsExact c') : (A.site Z χ).IsExact c := by
  have al {s} : (A.site Z χ).allowed s ↔ ∃ t : List A.vx, t.map Subtype.val = s :=
    ⟨fun h => ⟨s.attachWith _ h, List.attachWith_map_subtype_val _⟩, by rintro ⟨t, rfl⟩; exact List.forall_mem_map.2 fun v _ => v.2⟩
  have up {U : Set A.O} (u : IsTest univ U) : IsTest (A.O : Set X) (Subtype.val '' U) :=
    ⟨u.1.image continuous_subtype_val, ok.isOpen.isOpenMap_subtype_val _ u.2, image_subset_iff.2 fun y _ => y.2⟩
  have im {U : Set X} (u : IsTest A.O U) : Subtype.val '' (Subtype.val ⁻¹' U : Set A.O) = U := image_preimage_eq_of_subset fun y m => ⟨⟨y, u.3 m⟩, rfl⟩
  have down {U : Set X} (u : IsTest A.O U) : IsTest univ (Subtype.val ⁻¹' U : Set A.O) :=
    ⟨Subtype.isCompact_iff.2 ((im u).symm ▸ u.1), u.2.preimage continuous_subtype_val, subset_univ _⟩
  have e1 (γ : A.H) (s : List A.vx) : (s.map (γ • ·)).map Subtype.val = (s.map Subtype.val).map (γ.1 • ·) := by simp only [List.map_map]; rfl
  have e2 (γ : A.H) (U : Set A.O) : Subtype.val '' ((γ • ·) '' U) = (γ.1 • ·) '' (Subtype.val '' U) := by simp only [image_image]; rfl
  obtain ⟨h, a, e⟩ := ex _ rfl ⟨⟨funext fun _ => congrFun hc.nil _,
    fun s _ U W u w d => by simp only [image_union]; exact hc.dist _ (al.2 ⟨s, rfl⟩) _ _ (up u) (up w) (disjoint_image_of_injective Subtype.val_injective d),
    fun s U _ u d => hc.supp _ _ (al.2 ⟨s, rfl⟩) (up u) (disjoint_image_left.2 d),
    by rintro _ ⟨γ, rfl⟩ s U - u; rw [e1, e2]; exact hc.sym _ ⟨γ, γ.2, rfl⟩ _ _ (al.2 ⟨s, rfl⟩) (up u)⟩,
    fun s l => funext fun _ => congrFun (hc.deg _ (by rwa [List.length_map])) _, fun s U _ u => (cob_map _ _ _).symm.trans (hc.closed _ _ (al.2 ⟨s, rfl⟩) (up u))⟩
  obtain ⟨r, hr⟩ : ∃ r : List V → List A.vx, ∀ s : List A.vx, r (s.map Subtype.val) = s := Subtype.val_injective.list_map.hasLeftInverse
  refine ⟨fun s U => h (r s) (Subtype.val ⁻¹' U), ⟨by rw [show r [] = [] from hr [], a.nil]; rfl,
    fun s _ U W u w d => a.dist _ trivial _ _ (down u) (down w) (d.preimage _), fun s U l u d => ?_, fun g m s U l u => ?_⟩, fun s U l u => ?_⟩ <;>
    obtain ⟨s, rfl⟩ := al.1 l
  · rw [hr]; exact a.supp s _ trivial (down u) (d.preimage _)
  · obtain ⟨γ, m, rfl⟩ := m
    conv_lhs => rw [← e1 ⟨γ, m⟩, ← im u, ← e2 ⟨γ, m⟩, preimage_image_eq _ Subtype.val_injective]
    rw [hr, hr]; exact a.sym _ ⟨⟨γ, m⟩, rfl⟩ _ _ trivial (down u)
  · simp only [cob_map, hr, ← e s _ trivial (down u), im u]

namespace Cut
variable (cu : Cut A B Z Z' χ)
include cu

theorem extend (a : (B.site Z χ).IsCochain k) : ∃ k', (A.site Z χ).IsCochain k' ∧ ∀ s U, (∀ v ∈ s, v ∈ B.vx) → IsTest B.O U → k' s U = k s U := by
  have (s : List V) : ∃ m, IsDist univ m ∧ (∀ U, IsTest (A.O \ Z s) U → m U = 0) ∧ ((∀ v ∈ s, v ∈ B.vx) → ∀ U, IsTest B.O U → m U = k s U) := by
    by_cases l : ∀ v ∈ s, v ∈ B.vx
    · exact (flabby cu.isOpen (cu.ok.closed s) (a.dist s l) fun U u w => a.supp s U l u (subset_diff.1 w).2).imp fun m h => ⟨h.1, h.2.2, fun _ => h.2.1⟩
    · exact ⟨0, .zero, fun _ _ => rfl, fun h => (l h).elim⟩
  choose m di su eq using this
  obtain ⟨fr, act, mem⟩ : ∃ fr : List V → A.H, (∀ γ : A.H, ∀ s ≠ [], fr (List.map (γ • ·) s) = fr s * γ⁻¹) ∧
      ∀ s, (∀ v ∈ s, v ∈ B.vx) → ∀ v ∈ s, fr s • v ∈ B.vx := by
    obtain ⟨f, hf⟩ := ArtinSoluble.Z.K.exists_frame (Γ := A.H) (I := V) fun γ v h => Subtype.ext (cu.ok.free γ v h)
    choose! g hg using fun (s : List V) (h : ∃ γ : A.H, ∀ v ∈ s, γ • v ∈ B.vx) => h
    refine ⟨fun s => s.head?.elim 1 fun x => g (s.map ((f x)⁻¹ • ·)) * (f x)⁻¹, ?_, ?_⟩
    · rintro γ (_ | ⟨x, s⟩) <;> simp [hf, mul_smul, mul_assoc, Function.comp_def]
    · rintro (_ | ⟨x, s⟩) h v m
      · cases m
      exact (mul_smul (g _) (f x)⁻¹ v).symm ▸ hg ((x :: s).map ((f x)⁻¹ • ·)) ⟨f x, by simpa using h⟩ _ (List.mem_map_of_mem m)
  have co : (A.site Z χ).IsCochain fun s U => if s = [] then 0 else χ (fr s) * m (s.map ((fr s).1 • ·)) (((fr s).1 • ·) '' U) := by
    refine ⟨by ext; simp, fun s _ => ?_, fun s U _ u d => ?_, ?_⟩
    · split_ifs
      exacts [.zero, ((di _).image (.smul (fr s).1) (mapsTo_univ _ _)).const_mul _]
    · have t := test (fr s).2 u
      rw [su _ _ (t.of_sub (subset_diff.2 ⟨t.3, disjoint_image_left.2 (d.mono_right fun y => (cu.ok.inv _ s y).1)⟩))]; simp
    · rintro _ ⟨γ, h, rfl⟩ s U - -
      by_cases ne : s = []
      · simp [ne]
      have : fr (s.map (γ • ·)) = _ := act ⟨γ, h⟩ s ne
      simp [ne, this, ← mul_assoc, ← map_mul, Function.comp_def, smul_smul, image_image, -image_smul]
      rw [map_mul, mul_comm (χ _), ← map_mul, inv_mul_cancel_left]
  refine ⟨_, co, fun s U l u => ?_⟩
  obtain rfl | ne := eq_or_ne s []
  · simp [a.nil]
  obtain d | ⟨y, hu, hz⟩ := U.disjoint_or_nonempty_inter (Z s)
  · exact (co.supp s U (cu.le.1 s l) (u.mono cu.le.2) d).trans (a.supp s U l u d).symm
  have := cu.stab s ne l y (u.3 hu) hz _ (fr s).2 (mem s l)
  rw [if_neg ne, eq _ (List.forall_mem_map.2 (by exact mem s l)) _ (test this u)]
  exact a.sym _ ⟨_, this, rfl⟩ s U l u

theorem shrink (a : (A.site Z χ).IsCochain h) (ex : (B.site Z χ).IsExact h) :
    ∃ k, (A.site Z χ).IsCochain k ∧ (A.site Z' χ).IsCochain fun s U => h s U - cob (k · U) s := by
  obtain ⟨k₀, b, e⟩ := ex
  obtain ⟨k, b, f⟩ := cu.extend b
  have co := cochain_sub a (cu.ok.cob b)
  refine ⟨k, b, co.1, co.2, fun s U l u d => ?_, co.4⟩
  obtain rfl | ne := eq_or_ne s []
  · exact congrFun co.1 U
  refine (co.dist s l).eq_of_local .zero u fun y m => Kron.eventually_smallTestSets.2 ?_
  by_cases z : y ∈ Z s
  swap
  · exact ⟨_, (cu.ok.closed s).mem_nhds ⟨u.3 m, z⟩, fun W w => co.supp s W l (w.mono diff_subset) (subset_diff.1 w.3).2⟩
  obtain ⟨γ, g, l', o⟩ := cu.trans s ne l y (u.3 m) z (disjoint_left.1 d m)
  refine ⟨_, (cu.ok.isOpen.inter (cu.isOpen.preimage (continuous_const_smul γ))).mem_nhds ⟨u.3 m, o⟩, fun W w => ?_⟩
  have t : IsTest B.O ((γ • ·) '' W) := w.image (.smul γ) fun _ h => h.2
  have l' : ∀ v ∈ s.map (γ • ·), v ∈ B.vx := List.forall_mem_map.2 l'
  exact (co.sym _ ⟨γ, g, rfl⟩ s W l (w.mono inter_subset_left)).symm.trans (mul_eq_zero_of_right _
    (sub_eq_zero.2 ((e _ _ l' t).trans (cob_congr fun r k _ => (f r _ (fun v m => l' v (k m)) t).symm))))

theorem unique (low : ∀ i < n, ∀ h, (B.site Z χ).IsCocycle i h → (B.site Z χ).IsExact h) (hc : (A.site Z' χ).IsCocycle n c) (ex : (A.site Z χ).IsExact c) :
    (A.site Z' χ).IsExact c := by
  obtain ⟨h, a, e⟩ := ex
  replace e (s U l u) : cob (len n h · U) s = c s U := (cob_len s U).trans (ite_eq_iff'.2 ⟨fun _ => (e s U l u).symm, fun k => by simp [hc.deg s k]⟩)
  obtain ⟨k, -, b⟩ := cu.shrink (cochain_len a n) (by
    obtain _ | n := n
    · exact exact_zero (by simp +contextual [len, a.nil])
    exact low n n.lt_succ_self _ ⟨cu.le.cochain (cochain_len a _), fun s l => funext fun _ => if_neg l, fun s U l u =>
      (e s U (cu.le.1 s l) (u.mono cu.le.2)).trans (hc.supp s U (cu.le.1 s l) (u.mono cu.le.2) ((cu.disj s l).mono_left u.3))⟩)
  exact ⟨_, b, fun s U l u => by simp [cob_sub, e s U l u]⟩

theorem lift (hc : (A.site Z χ).IsCocycle n c) (ex : (B.site Z χ).IsExact c) : ∃ c', (A.site Z' χ).IsCocycle n c' ∧ (A.site Z χ).IsExact (c - c') := by
  obtain ⟨k, a, b⟩ := cu.shrink hc.1 ex
  refine ⟨_, ⟨cochain_len b (n + 1), fun s l => funext fun _ => if_neg l, fun s U l u => by simp [cob_len, cob_sub, hc.closed s U l u]⟩,
    _, cochain_len a n, fun s U _ _ => ?_⟩
  rw [cob_len]; split_ifs with l <;> simp [len, l, hc.deg s]

end ArtinAllFields.EF.Op.StandardFlagCohomology.Area.Cut
