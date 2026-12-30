import Gln.AnabelianGeometry.CoveringTowers.Algebra.Factorial
import Gln.AnabelianGeometry.CoveringTowers.Algebra.Reflexive

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

open IsLocalRing nonZeroDivisors

variable {L ι : Type} [CommRing L]

structure IsNode (δ G : L) : Prop where
  mul_eq_zero : δ * G = 0
  not_dvd : ¬ δ ∣ G
  not_dvd' : ¬ G ∣ δ
  left : IsRegularLocalRing (L ⧸ Ideal.span {δ})
  right : IsRegularLocalRing (L ⧸ Ideal.span {G})
  both : IsRegularLocalRing (L ⧸ Ideal.span {δ, G})

def IsRowSaturated (β : ι → ι → L) : Prop :=
  ∀ h ∈ L⁰, ∀ v, h • v ∈ Submodule.span L (Set.range β) → v ∈ Submodule.span L (Set.range β)

namespace IsNode

variable {δ G : L}

theorem prime_left (N : IsNode δ G) : Prime δ :=
  have := N.left
  (Ideal.span_singleton_prime fun h : δ = 0 => N.not_dvd' (h ▸ dvd_zero _)).1
    ((Ideal.Quotient.isDomain_iff_prime _).1 (RegularLocal.isDomain _))

theorem prime_right (N : IsNode δ G) : Prime G :=
  have := N.right
  (Ideal.span_singleton_prime fun h : G = 0 => N.not_dvd (h ▸ dvd_zero _)).1
    ((Ideal.Quotient.isDomain_iff_prime _).1 (RegularLocal.isDomain _))

theorem eq_zero (N : IsNode δ G) {x : L} (h : δ ∣ x) (h' : G ∣ x) : x = 0 := by
  obtain ⟨y, rfl⟩ := h
  obtain ⟨z, rfl⟩ := (N.prime_right.dvd_or_dvd h').resolve_left N.not_dvd'
  rw [← mul_assoc, N.mul_eq_zero, zero_mul]

theorem mem_nonZeroDivisors (N : IsNode δ G) {x : L} (h : ¬ δ ∣ x) (h' : ¬ G ∣ x) : x ∈ L⁰ :=
  mem_nonZeroDivisors_iff_right.2 fun y hy =>
    N.eq_zero ((N.prime_left.dvd_or_dvd (hy ▸ dvd_zero δ : δ ∣ y * x)).resolve_right h)
      ((N.prime_right.dvd_or_dvd (hy ▸ dvd_zero G : G ∣ y * x)).resolve_right h')

theorem mem_left {x : L} (h : δ ∣ x) : x ∈ Ideal.span {δ, G} :=
  Ideal.mem_of_dvd _ h (Ideal.subset_span (by simp))

theorem mem_right {x : L} (h : G ∣ x) : x ∈ Ideal.span {δ, G} :=
  Ideal.mem_of_dvd _ h (Ideal.subset_span (by simp))

variable [Fintype ι]

theorem dvd_sub_sum {c l : L} (hc : Prime c) {b o μ : ι → L} {e : L} (he : ¬ c ∣ e)
    (hb : ∀ i, c ∣ b i - o i * e) (h : c ∣ ∑ i, μ i * b i - l * e) : c ∣ l - ∑ i, μ i * o i := by
  refine (hc.dvd_or_dvd ?_).resolve_right he
  convert dvd_sub (Finset.dvd_sum (s := .univ) fun i _ => (hb i).mul_left (μ i)) h using 1
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  ring

theorem exists_isUnit_of_dvd [IsLocalRing L] {c : L} (hc : Prime c) {o μ : ι → L}
    (h : c ∣ 1 - ∑ i, μ i * o i) : ∃ i, IsUnit (o i) := by
  by_contra! H
  have h1 : 1 - ∑ i, μ i * o i ∈ maximalIdeal L := Ideal.mem_of_dvd _ h hc.2.1
  have h2 : ∑ i, μ i * o i ∈ maximalIdeal L := Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (H i)
  simpa using Ideal.add_mem _ h1 h2

omit [Fintype ι] in
theorem dvd_of_mem_span {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsNoetherianRing R] {d o : ι → R} {k : ι} (hk : d k ≠ 0) (h : ∀ i, o k * d i = d k * o i)
    (ho : ∀ i, o i ∈ Ideal.span (Set.range d)) : d k ∣ o k := by
  let f := Algebra.linearMap R (FractionRing R)
  have hf : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  have hk' : algebraMap R (FractionRing R) (d k) ≠ 0 := (map_ne_zero_iff _ hf).2 hk
  have : IsIntegral R (f (o k) / f (d k)) := by
    refine isIntegral_of_smul_mem_submodule (Submodule.map f (Ideal.span (Set.range d)))
      ((Submodule.ne_bot_iff _).2 ⟨_, ⟨d k, Ideal.subset_span ⟨k, rfl⟩, rfl⟩, hk'⟩)
      (.map _ (IsNoetherian.noetherian _)) _ ?_
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨o i, ho i, ?_⟩
      simp only [f, Algebra.linearMap_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, ← map_mul, h, map_mul, mul_div_cancel_left₀ _ hk']
    | zero => simp only [map_zero, smul_zero, Submodule.zero_mem]
    | add x y _ _ hx hy => rw [map_add, smul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul, smul_comm]; exact Submodule.smul_mem _ _ hx
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨c, hf (by rw [map_mul, hc]; exact (mul_div_cancel₀ _ hk').symm)⟩

variable [IsLocalRing L] {β : ι → ι → L} {d : ι → L}

theorem exists_isUnit_factor (N : IsNode δ G) (hs : IsRowSaturated β)
    (hd : ∀ i j, δ ∣ β i j - d i * d j) {o o' : ι → L} (ho : ∀ i j, G ∣ β i j - o i * o' j) {k : ι}
    (hk : d k ∉ Ideal.span {δ, G}) : ∃ i, IsUnit (o i) := by
  have := N.both
  have := RegularLocal.isDomain (L ⧸ Ideal.span {δ, G})
  have := RegularLocal.uniqueFactorizationMonoid (L ⧸ Ideal.span {δ, G})
  set φ := Ideal.Quotient.mk (Ideal.span {δ, G})
  have h1 (i j) : φ (β i j) = φ (d i) * φ (d j) := Ideal.Quotient.eq.2 (mem_left (hd i j))
  have h2 (i j) : φ (β i j) = φ (o i) * φ (o' j) := Ideal.Quotient.eq.2 (mem_right (ho i j))
  have hdk : φ (d k) ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.1 hk
  have hβ : φ (β k k) ≠ 0 := h1 k k ▸ mul_ne_zero hdk hdk
  obtain ⟨hok, hok'⟩ := mul_ne_zero_iff.1 (h2 k k ▸ hβ)
  have nl {x} (h : φ x ≠ 0) : ¬ δ ∣ x := fun h' => h (Ideal.Quotient.eq_zero_iff_mem.2 (mem_left h'))
  have nr {x} (h : φ x ≠ 0) : ¬ G ∣ x := fun h' => h (Ideal.Quotient.eq_zero_iff_mem.2 (mem_right h'))
  have glue (l l' : L) (h : ∀ j, φ l * φ (d j) = φ l' * φ (o' j)) :
      ∃ μ : ι → L, δ ∣ l - ∑ i, μ i * d i ∧ G ∣ l' - ∑ i, μ i * o i := by
    have (j : ι) : ∃ v, δ ∣ v - l * d j ∧ G ∣ v - l' * o' j := by
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1
        (Ideal.Quotient.eq.1 (h j : φ (l * d j) = φ (l' * o' j)))
      exact ⟨l * d j - a * δ, ⟨-a, by ring⟩, b, by linear_combination -hab⟩
    choose v hv hv' using this
    have aux {c l : L} {x y : ι → L} (hb : ∀ i j, c ∣ β i j - x i * y j) (hv : ∀ j, c ∣ v j - l * y j)
        (j) : c ∣ β k k * v j - v k * β k j := by
      simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_mul] at hb hv ⊢
      rw [hb, hb, hv, hv]; ring
    have : β k k • v = v k • β k :=
      funext fun j => sub_eq_zero.1 (N.eq_zero (aux hd hv j) (aux ho hv' j))
    obtain ⟨μ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 <|
      hs _ (N.mem_nonZeroDivisors (nl hβ) (nr hβ)) v
        (this ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    exact ⟨μ, dvd_sub_sum N.prime_left (nl hdk) (hd · k) (by simpa using hv k),
      dvd_sub_sum N.prime_right (nr hok') (ho · k) (by simpa using hv' k)⟩
  have cross (i j) : φ (o' i) * φ (d j) = φ (d i) * φ (o' j) := mul_left_cancel₀ hok (by
    linear_combination φ (d j) * (h1 k i - h2 k i) - φ (d i) * (h1 k j - h2 k j))
  obtain ⟨c, hc⟩ := dvd_of_mem_span (d := fun i => φ (d i)) (o := fun i => φ (o' i)) hdk (cross k)
    fun i => by
      obtain ⟨μ, h, -⟩ := glue _ _ (cross i)
      rw [show φ (o' i) = φ _ from Ideal.Quotient.eq.2 (mem_left h), map_sum]
      exact Ideal.sum_mem _ fun i _ => by
        rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨c, rfl⟩ : ∃ x, φ x = c := Ideal.Quotient.mk_surjective c
  obtain ⟨μ, -, h⟩ := glue c 1 fun j => mul_left_cancel₀ hdk (by
    rw [map_one]; linear_combination cross k j - φ (d j) * hc)
  exact exists_isUnit_of_dvd N.prime_right h

theorem exists_eq_mul {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (b : ι → ι → R) (h : ∀ i j k l, b i j * b k l = b i l * b k j) :
    ∃ o o' : ι → R, ∀ i j, b i j = o i * o' j := by
  by_cases! H : ∀ i j, b i j = 0
  · exact ⟨0, 0, by simpa⟩
  obtain ⟨k, l, hkl⟩ := H
  obtain ⟨a, o', ha, ho'⟩ := ReflexiveModule.exists_primitive (R := R) (m := b k)
    fun h => hkl (congrFun h l)
  have (i : ι) : ∃ c : R, b i = c • o' :=
    ReflexiveModule.exists_eq_smul_of_primitive ho' hkl (b := b i l * a) (by
      rw [mul_smul, ← ha]; exact funext fun j => (mul_comm _ _).trans (h i j k l))
  choose o ho using this
  exact ⟨o, o', fun i => congrFun (ho i)⟩

theorem exists_isUnit (N : IsNode δ G) (hs : IsRowSaturated β) (hs' : IsRowSaturated fun i j => β j i)
    (hm : ∀ i j k l, β i j * β k l = β i l * β k j) (hd : ∀ i j, δ ∣ β i j - d i * d j) {t : ι}
    (ht : δ ∣ d t - G) : ∃ i, IsUnit (d i) := by
  by_cases! H : ∀ k, d k ∈ Ideal.span {δ, G}
  · choose a b hab using fun k => Ideal.mem_span_pair.1 (H k)
    have h0 := N.mul_eq_zero
    obtain ⟨u, hu⟩ := ht
    have hreg : G * G + δ ∈ L⁰ := N.mem_nonZeroDivisors
      (fun h => N.not_dvd ((N.prime_left.dvd_or_dvd (dvd_add_self_right.1 h)).elim id id))
      fun h => N.not_dvd' ((dvd_add_right (dvd_mul_right _ _)).1 h)
    have : (G * G + δ) • (fun j => b j * G) = G • β t := funext fun j => by
      obtain ⟨w, hw⟩ := hd t j
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination G * G * hab j - G * hw - G * d j * hu + (b j - w - d j * u - G * a j) * h0
    obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 <|
      hs _ hreg (fun j => b j * G) (this ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩))
    have hμ : ∑ i, μ i * β i t = b t * G := by simpa using congrFun hμ t
    exact exists_isUnit_of_dvd N.prime_left (μ := μ) <| dvd_sub_sum N.prime_left
      (fun h : δ ∣ d t => N.not_dvd ((dvd_sub_right h).1 ⟨u, hu⟩)) (hd · t)
      ⟨-a t, by linear_combination hμ + hab t⟩
  obtain ⟨k, hk⟩ := H
  have := N.right
  have := RegularLocal.isDomain (L ⧸ Ideal.span {G})
  have := RegularLocal.uniqueFactorizationMonoid (L ⧸ Ideal.span {G})
  obtain ⟨o, o', ho⟩ := exists_eq_mul (fun i j => Ideal.Quotient.mk (Ideal.span {G}) (β i j))
    fun i j k l => by rw [← map_mul, hm, map_mul]
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left o
  obtain ⟨o', rfl⟩ := Ideal.Quotient.mk_surjective.comp_left o'
  replace ho (i j) : G ∣ β i j - o i * o' j := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (ho i j))
  obtain ⟨i, hi⟩ := N.exists_isUnit_factor hs hd ho hk
  obtain ⟨j, hj⟩ := N.exists_isUnit_factor hs' (fun i j => mul_comm (d j) _ ▸ hd j i) (o := o') (o' := o)
    (fun i j => mul_comm (o j) _ ▸ ho j i) hk
  refine ⟨i, by_contra fun h => (?_ : o i * o' j ∈ maximalIdeal L) (hi.mul hj)⟩
  rw [show o i * o' j = β i j - d i * d j - (β i j - o i * o' j) + d i * d j by ring]
  exact add_mem (sub_mem (Ideal.mem_of_dvd _ (hd i j) N.prime_left.2.1)
    (Ideal.mem_of_dvd _ (ho i j) N.prime_right.2.1)) (Ideal.mul_mem_right _ _ h)

end IsNode

end MainClauses.AnabelianReciprocity.Tower.Cyclic
