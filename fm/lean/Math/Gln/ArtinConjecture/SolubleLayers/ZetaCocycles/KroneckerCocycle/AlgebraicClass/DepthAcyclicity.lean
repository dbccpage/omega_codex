import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.AlgebraicClass.LeadingCoefficients
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic
noncomputable section
open Matrix Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.AlgClass
variable {J : Type} [Fintype J] {L L' : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {θ θ' F F' G : (J → ℂ) → ℂ} {X X' : Set (J → ℂ)}
variable [Nonempty J] {I : Type} {U : I → Set (J → ℂ)} {r : ℕ} {c : List I → (J → ℂ) → ℂ} {kill : Set ((J → ℂ) →₀ ℂ)}

omit [Nonempty J] in
theorem aff_meet (hX : IsAff L X) (hU : ∀ i, IsAff L (U i)) (s : List I) : IsAff L (X ∩ meet U s) := by
  induction s with
  | nil => simpa
  | cons i s ih => rw [meet_cons, inter_left_comm]; exact (hU i).inter ih

theorem IsUnivOrAffine.aff (hX : IsUnivOrAffine L X) (hU : ∀ i, IsAff L (U i)) {s : List I} (hs : s ≠ []) : IsAff L (X ∩ meet U s) := by
  obtain ⟨i, s, rfl⟩ := List.exists_cons_of_ne_nil hs
  rcases hX with rfl | hX
  exacts [by simpa using aff_meet (hU i) hU s, aff_meet hX hU _]

theorem IsUnivOrAffine.meet (hX : IsUnivOrAffine L X) (hU : ∀ i, IsAff L (U i)) (s : List I) : IsUnivOrAffine L (X ∩ meet U s) := by
  rcases eq_or_ne s [] with rfl | hs
  exacts [by simpa, .inr (hX.aff hU hs)]

theorem ev_lists [Finite I] {α : Type} {f : Filter α} [f.NeBot] {p : List I → α → Prop}
    (h : ∀ s : List I, s.length = r → ∀ᶠ a in f, p s a) : ∃ a, ∀ s : List I, s.length = r → p s a :=
  ((eventually_all_finite (List.finite_length_eq I r)).2 h).exists

theorem act_bd (hX : IsUnivOrAffine L X) (hU : ∀ i, IsAff L (U i)) (h : c ∈ bd (nat L) X U r) (μ : GA L) :
    (fun s => act ℂ μ (c s)) ∈ bd (nat L) X U r :=
  bd_map h _ (fun s _ hf => act_zero (hX.meet hU s).stable hf μ) fun s _ hf => act_nat (hX.meet hU s) hf μ

theorem devissage [Finite I] (hL : IsLat L) (hX : IsUnivOrAffine L X) (hU : ∀ i, IsAff L (U i))
    (ha : ∀ s : List I, s.length = r → IsAff L (X ∩ meet U s)) (μ : GA L)
    (h : ∀ c ∈ cechCocycles (towerRegularFunctions L) X U r, (fun s => act ℂ μ (c s)) ∈ bd (towerRegularFunctions L) X U r) (hc : c ∈ cechCocycles (nat L) X U r) :
    ∃ n : ℕ, (fun s => act ℂ (μ ^ n) (c s)) ∈ bd (nat L) X U r := by
  obtain ⟨n, hn⟩ := ev_lists fun s l => (co_spec hL (ha s l) (hc.1 s l)).2.1
  have au := hX.meet hU
  use n
  induction n generalizing c with
  | zero =>
    exact act_bd hX hU (bd_congr (zero_mem _) fun s l z hz =>
      ((co_spec hL (ha s l) (hc.1 s l)).1 z hz).symm.trans (hn s l 0 le_rfl z hz)) _
  | succ n ih =>
    choose! e e1 e2 using fun (m : J →₀ ℕ) (hm : m.degree = n) => h _ (map_mem_cechCocycles hc (co hL m) (fun s _ => co_null hL (au s).stable m)
      fun s l => (co_spec hL (ha s l) (hc.1 s l)).2.2 m fun m' lt => hn s l m' (by omega))
    choose! E E1 E2 using fun (s : List I) (l : s.length + 1 = r) => exists_lift hL (au s) n (e · s) fun m hm => e1 m hm s l
    have := ih (sub_mem (map_mem_cechCocycles hc (act ℂ μ) (fun s _ hf => act_zero (au s).stable hf μ) fun s l => act_nat (au s) (hc.1 s l) μ)
      (coboundary_mem_cechCocycles nat_anti E1)) fun s l m hm z hz => by
        rw [Pi.sub_apply, map_sub, Pi.sub_apply, sub_eq_zero, co_act, map_cob, cob_apply,
          cob_congr fun t ht l' => E2 t (l'.trans l) m hm z (sub_meet ht hz)]
        split_ifs with eq
        · rw [← cob_apply]; exact e2 m eq s l z hz
        · rw [cob_zero]; exact act_zero (au s).stable (hn s l m (by omega)) μ z hz
    refine bd_congr (add_mem this (act_bd (c := cob E) hX hU ⟨E, E1, fun _ _ _ _ => rfl⟩ (μ ^ n))) fun s _ z _ => ?_
    simp [pow_succ]

theorem ex_nat_finite [Finite I] (hX : IsAff L X) (hU : ∀ i, IsAff L (U i)) (s : Finset (J → ℂ))
    (hs : ∀ z ∈ X, (∃ i, z ∈ U i) ∨ ∃ x ∈ s, z - x ∈ L) (hr : s = ∅ ∨ r < Fintype.card J) : IsCechExactAt (nat L) X U r := fun c hc => by
  suffices h : IsCechExactAt (towerRegularFunctions L) X U r by
    simpa using devissage (aff_lat hX) (.inr hX) hU (fun s _ => aff_meet hX hU s) 1 (fun c hc => by simpa using h hc) hc
  intro c hc
  obtain ⟨L', hL'⟩ := ev_lists fun s l => eventually_isReg_of_mem_treg (aff_meet hX hU s) (hc.1 s l)
  obtain ⟨s', s0, hs'⟩ := L'.exists_finset (aff_lat hX) s
  obtain ⟨e, e1, e2⟩ := (L'.aff hX).exactAt (fun i => L'.aff (hU i)) s' (by simpa only [hs'] using hs) (hr.imp_left s0) c hL' hc.2
  exact ⟨e, fun s l => mem_treg_of_isReg (aff_lat hX) L'.2.2 (e1 s l), fun s l z hz => sub_eq_zero.1 (e2 s l hz)⟩

omit [Nonempty J] in
theorem exists_subcover (hU : ∀ i, IsAff L (U i)) : ∃ t : Finset I, ∀ z, (∃ i, z ∈ U i) → ∃ i : t, z ∈ U i :=
  let ⟨t, ht⟩ := IsAff.finite_subcover hU; ⟨t, fun z hz => by simpa using ht.ge (mem_iUnion.2 hz)⟩

theorem ex_nat (hX : IsAff L X) (hU : ∀ i, IsAff L (U i)) (s : Finset (J → ℂ))
    (hs : ∀ z ∈ X, (∃ i, z ∈ U i) ∨ ∃ x ∈ s, z - x ∈ L) (hr : s = ∅ ∨ r < Fintype.card J) : IsCechExactAt (nat L) X U r := by
  obtain ⟨t, ht⟩ := exists_subcover hU
  refine ex_of_sub nat_anti (Subtype.val : t → I) (ex_nat_finite hX (fun _ => hU _) s (fun z hz => (hs z hz).imp_left (ht z)) hr)
    fun s ne j => ex_nat_finite (aff_meet hX hU s) (fun _ => hU _) ∅ (fun z hz => .inl (ht z ⟨_, hz.2 _ (List.head_mem ne)⟩)) (.inl rfl)

variable (L kill) in
def sheaf (X : Set (J → ℂ)) : Submodule ℂ ((J → ℂ) → ℂ) := nat L X ⊓ nil ℂ kill X

omit [Nonempty J] in
theorem sheaf_anti : Antitone (sheaf L kill) := fun _ _ h => inf_le_inf (nat_anti h) (nil_anti h)

theorem sheaf_univ (h1 : ∃ ν ∈ kill, (ν.sum fun _ c => c) = 1) (h : F ∈ sheaf L kill univ) : F = 0 := by
  obtain ⟨ν, hν, e⟩ := h1
  obtain ⟨a, rfl⟩ := nat_univ h.1
  obtain ⟨n, hn⟩ := (h.2 ν hν).exists
  have : conv ν (fun _ : J → ℂ => a) = fun _ => a := by
    ext z; rw [conv_apply, ← Finset.sum_smul, show ∑ i ∈ ν.support, ν i = 1 from e, one_smul]
  rw [Module.End.pow_apply, Function.iterate_fixed this] at hn
  exact funext fun z => hn z trivial

theorem act_trivial [Finite I] (hL : IsLat L) (hU : ∀ i, IsAff L (U i)) (cov : ∀ z, ∃ i, z ∈ U i)
    (ha : ∀ s : List I, s.length = r → IsAff L (univ ∩ meet U s)) {μ : GA L}
    (hμ : ∀ (f : (J → ℂ) → ℂ) z, (∀ a : L, f (z + a) = f z) → act ℂ μ f z = 0) (hc : c ∈ cechCocycles (towerRegularFunctions L) univ U r) :
    (fun s => act ℂ μ (c s)) ∈ bd (towerRegularFunctions L) univ U r := by
  classical
  have au := IsUnivOrAffine.meet (.inl rfl) hU
  obtain ⟨L', hL'⟩ := ev_lists fun s l => eventually_isReg_of_mem_treg (ha s l) (hc.1 s l)
  obtain ⟨Q, _, _, q, sur, ker⟩ := exists_quot hL (L'.lat hL) L'.2.1
  choose o ho using id sur
  have per : ∀ s, s.length = r → ∀ z ∈ univ ∩ meet U s, ∀ a b : L, q a = q b → c s (z + a) = c s (z + b) := fun s l z hz a b e =>
    Variety.eq_of_period (hL' s l) ((au s).stable z hz a a.2) ((au s).stable z hz b b.2) (by
      simpa using ker (a - b) (by simp [e]))
  let P (y : AddChar Q ℂ) (s : List I) := act ℂ (∑ g, y (-g) • tr (o g)) (c s)
  have hP : ∀ y s z, P y s z = ∑ g, y (-g) * c s (z + o g) := by simp [P]
  have eig : ∀ y s, s.length = r → ∀ z ∈ univ ∩ meet U s, ∀ a : L, P y s (z + a) = y (q a) * P y s z := fun y s l z hz a => by
    rw [hP, hP, Finset.mul_sum]
    refine Fintype.sum_equiv (.addLeft (q a)) _ _ fun g => ?_
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, per s l z hz (o _) (a + o g) (by simp [ho])]
    simp [add_assoc]
  have ab := fun {c} (h : c ∈ bd (towerRegularFunctions L) univ U r) =>
    bd_map h (act ℂ μ) (fun s _ hf => act_zero (au s).stable hf μ) fun s _ hf => act_mem_treg (au s) hf μ
  have h1 : ∀ y, (fun s => act ℂ μ (P y s)) ∈ bd (towerRegularFunctions L) univ U r := fun y => by
    by_cases hy : y.compAddMonoidHom q = 1
    · refine bd_congr (zero_mem _) fun s l z hz => hμ _ _ fun a => ?_
      rw [eig y s l z hz, show y (q a) = 1 from DFunLike.congr_fun hy a, one_mul]
    have hc' : P y ∈ cechCocycles (towerRegularFunctions L) univ U r :=
      map_mem_cechCocycles hc _ (fun s _ hf => act_zero (au s).stable hf _) fun s l => act_mem_treg (au s) (hc.1 s l) _
    obtain ⟨e, e1, e2⟩ := exactAt_bundle hU (iUnion_eq_univ_iff.2 cov) hy r (P y) (by
      rintro (_ | ⟨i, s⟩) l
      · exact eq_zero_of_mem_treg_univ (L := L) (by simpa using hc'.1 _ l)
      · obtain ⟨L', h⟩ := (eventually_isReg_of_mem_treg (ha _ l) (hc'.1 _ l)).exists
        exact ⟨⟨L', L'.2.1, by simpa using h⟩, fun a z hz => eig y _ l z ⟨trivial, hz⟩ a⟩) fun s l z hz => hc'.2 s l z ⟨trivial, hz⟩
    refine ab ⟨e, ?_, fun s l z hz => sub_eq_zero.1 (e2 s l hz.2)⟩
    rintro (_ | ⟨i, s⟩) l
    · exact .inl (e1 _ l)
    · obtain ⟨⟨L', le, h⟩, -⟩ := e1 _ l
      exact mem_treg_of_isReg hL (tors_eq hL h.choose_spec.1.lat le) (by simpa using h)
  have h2 : (Fintype.card Q : ℂ) • c - ∑ y, P y ∈ bd (towerRegularFunctions L) univ U r := bd_congr (zero_mem _) fun s l z hz => by
    simp only [Pi.sub_apply, Finset.sum_apply, hP]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, AddChar.sum_apply_eq_ite, per s l z hz (o 0) 0 (by simp [ho])]
  refine (Submodule.smul_mem_iff _ (by simp : (Fintype.card Q : ℂ) ≠ 0)).1
    (bd_congr (add_mem (ab h2) (sum_mem fun y (_ : y ∈ Finset.univ) => h1 y)) fun s _ z _ => ?_)
  simp

variable (hk : ∀ ν ∈ kill, ∀ a ∈ ν.support, a ∈ L)
include hk

theorem null_le_sheaf (hX : IsUnivOrAffine L X) : null X ≤ sheaf L kill X := fun _ h => ⟨null_le_nat hX h, nil_of_zero hk hX.stable h⟩

theorem bd_sheaf (hL : IsLat L) (hX : IsUnivOrAffine L X) (hU : ∀ i, IsAff L (U i)) (hc : c ∈ cechCocycles (sheaf L kill) X U r)
    (h : c ∈ bd (nat L) X U r) : c ∈ bd (sheaf L kill) X U r := by
  obtain ⟨e, e1, e2⟩ := h
  have au := hX.meet hU
  choose! μ h1 h2 _ using fun s l => exists_proj (B' := ℂ) hk hL.fg (au s).stable (nat_quasi (au s) (e1 s l)) (zero_mem _)
  refine ⟨fun s => act ℂ (μ s) (e s), fun s l => ⟨act_nat (au s) (e1 s l) _, h1 s l⟩, fun s l z hz => ?_⟩
  rw [e2 s l z hz, ← sub_eq_zero, ← Pi.sub_apply]
  refine nil_fittingComplement hk (au s).stable (sub_mem ?_ (cob_mem fun t ht l' => nil_anti (sub_meet ht) (h1 t (l'.trans l)))) ?_ z hz
  · exact (Submodule.sub_mem_iff_right _ (hc.1 s l).2).1 (nil_of_zero hk (au s).stable fun z hz => sub_eq_zero.2 (e2 s l z hz))
  · rw [← cob_sub]; exact cob_mem fun t ht l' => fittingComplement_anti (sub_meet ht) (h2 t (l'.trans l))

theorem ex_sheaf (hX : IsAff L X) (hU : ∀ i, IsAff L (U i)) (s : Finset (J → ℂ))
    (hs : ∀ z ∈ X, (∃ i, z ∈ U i) ∨ ∃ x ∈ s, z - x ∈ L) (hr : s = ∅ ∨ r < Fintype.card J) : IsCechExactAt (sheaf L kill) X U r :=
  fun _ hc => bd_sheaf hk (aff_lat hX) (.inr hX) hU hc (ex_nat hX hU s hs hr (cechCocycles_mono (fun _ => inf_le_left) hc))

theorem ex_univ (h1 : ∃ ν ∈ kill, (ν.sum fun _ c => c) = 1) (hU : ∀ i, IsAff L (U i)) (cov : ∀ z, ∃ i, z ∈ U i) :
    IsCechExactAt (sheaf L kill) univ U r := by
  wlog fin : Finite I generalizing I
  · obtain ⟨t, ht⟩ := exists_subcover hU
    exact ex_of_sub sheaf_anti (Subtype.val : t → I) (this (fun _ => hU _) (fun z => ht z (cov z)) inferInstance)
      fun s ne j => ex_sheaf hk (IsUnivOrAffine.aff (.inl rfl) hU ne) (fun _ => hU _) ∅ (fun z _ => .inl (ht z (cov z))) (.inl rfl)
  have hL := aff_lat (hU (cov 0).choose)
  intro c hc
  rcases eq_or_ne r 0 with rfl | hr
  · refine bd_congr (zero_mem _) fun s l z _ => congrFun (sheaf_univ (L := L) h1 ?_) z
    simpa [List.length_eq_zero_iff.1 l] using hc.1 s l
  have ha : ∀ s : List I, s.length = r → IsAff L (univ ∩ meet U s) := fun s l => IsUnivOrAffine.aff (.inl rfl) hU (by rintro rfl; exact hr l.symm)
  obtain ⟨ν, hν, e⟩ := h1
  let K : Ideal (GA L) :=
    { carrier := {μ | (fun s => act ℂ μ (c s)) ∈ bd (nat L) univ U r}
      zero_mem' := bd_congr (zero_mem _) (by simp)
      add_mem' := fun a b => bd_congr (Submodule.add_mem _ a b) (by simp)
      smul_mem' := fun μ _ a => bd_congr (act_bd (.inl rfl) hU a μ) (by simp) }
  have k1 : 1 - toLatticeGroupAlgebra L ν ∈ K.radical := by
    refine devissage hL (.inl rfl) hU ha _ (fun c => act_trivial hL hU cov ha fun f z hf => ?_) (cechCocycles_mono (fun _ => inf_le_left) hc)
    rw [map_sub, act_toGroupAlgebra_eq_conv (hk ν hν), map_one, LinearMap.sub_apply, Pi.sub_apply, conv_apply, sub_eq_zero, Module.End.one_apply,
      ← one_smul ℂ (f z), ← e, Finsupp.sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a h => by rw [sub_eq_add_neg, hf ⟨-a, neg_mem (hk ν hν a h)⟩]
  have k2 : toLatticeGroupAlgebra L ν ∈ K.radical := by
    obtain ⟨n, hn⟩ := ev_lists fun s l => (hc.1 s l).2 ν hν
    exact ⟨n, bd_congr (zero_mem _) fun s l => by rw [map_pow, act_toGroupAlgebra_eq_conv (hk ν hν)]; exact hn s l⟩
  obtain ⟨n, hn⟩ := add_mem k1 k2
  exact bd_sheaf hk hL (.inl rfl) hU hc (bd_congr hn (by simp))

end ArtinSoluble.Z.K.AlgClass
