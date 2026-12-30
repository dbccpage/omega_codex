import Gln.ArtinConjecture.AllFields.GaloisPoints.ZariskiTangent
noncomputable section
namespace ArtinAllFields.Gal.Pres
open ArtinSoluble ArtinSoluble.CA IsLocalRing
variable {p : ℕ} {R R₀ A Y : Type} [CommRing R] [CommRing R₀] [CommRing A] [CommRing Y]

structure Nil (p : ℕ) (𝔪 : Ideal R) : Prop where
  pow : ∃ k : ℕ, 𝔪 ^ k = ⊥
  p_mem : (p : R) ∈ 𝔪

theorem Nil.map {𝔪 : Ideal R} (h : Nil p 𝔪) (f : R →+* R₀) : Nil p (𝔪.map f) :=
  ⟨h.1.imp fun k e => by rw [← Ideal.map_pow, e, Ideal.map_bot], map_natCast f p ▸ Ideal.mem_map_of_mem f h.2⟩

structure Small (p : ℕ) (π : R →+* R₀) (𝔪 : Ideal R₀) : Prop where
  nil : Nil p 𝔪
  surj : Function.Surjective π
  mul : ∀ a ∈ 𝔪.comap π, ∀ z ∈ RingHom.ker π, a * z = 0

theorem Small.comap {π : R →+* R₀} {𝔪} (h : Small p π 𝔪) : Nil p (𝔪.comap π) := by
  obtain ⟨k, e⟩ := h.nil.1
  refine ⟨⟨k + 1, ?_⟩, by simpa using h.nil.2⟩
  rw [pow_succ', eq_bot_iff, Ideal.mul_le]
  exact fun a ha z hz => h.mul a ha z (e.le (Ideal.le_comap_pow π k hz))

theorem exists_sec {X Z : Type} {f : X → Z} (h : Function.Surjective f) {x z} (e : f x = z) :
    ∃ s : Z → X, (∀ a, f (s a) = a) ∧ s z = x := by
  classical
  refine ⟨fun a => if a = z then x else Function.surjInv h a, fun a => ?_, by simp⟩
  dsimp only
  split_ifs with c
  exacts [e.trans c.symm, Function.surjInv_eq h a]

theorem hom_ext {s : Set A} (hs : ∀ z : A, ∃ a : ℤ, z - a ∈ Ideal.span s) {f g : A →+* R} (e : ∀ x ∈ s, f x = g x)
    {k : ℕ} (hk : Ideal.span s ^ k ≤ RingHom.ker f) (z) : f z = g z := by
  have (k : ℕ) : ∀ z, f z - g z ∈ (Ideal.span s).map f ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have (z) (hz : z ∈ Ideal.span s) : ∀ c, f (c * z) - g (c * z) ∈ (Ideal.span s).map f ^ (k + 1) := by
        induction hz using Submodule.span_induction with
        | mem x h =>
          intro c
          rw [map_mul, map_mul, ← e x h, ← sub_mul, pow_succ]
          exact Ideal.mul_mem_mul (ih c) (Ideal.mem_map_of_mem f (Ideal.subset_span h))
        | zero => simp
        | add x y _ _ a b => intro c; rw [mul_add, map_add, map_add, add_sub_add_comm]; exact add_mem (a c) (b c)
        | smul r x _ a => intro c; rw [smul_eq_mul, ← mul_assoc]; exact a _
      intro z
      obtain ⟨a, h⟩ := hs z
      simpa using this _ h 1
  have := this k z
  rwa [← Ideal.map_pow, (Ideal.map_eq_bot_iff_le_ker f).2 hk, Ideal.mem_bot, sub_eq_zero] at this

def Lifts (p : ℕ) (I : Ideal Y) {ι : Type} (y : ι → Y) (m : ℕ) : Prop :=
  ∀ (R R₀ : Type) [CommRing R] [CommRing R₀] (π : R →+* R₀) (𝔪 : Ideal R₀), Small p π 𝔪 → ∀ f : Y →+* R₀,
    (∀ z ∈ nonunits Y, f z ∈ 𝔪) → I ≤ RingHom.ker f → ∀ y' : ι → R, (∀ i, π (y' i) = f (y i)) →
    ∃ s : Finset R, s.card ≤ m ∧ (∀ a ∈ s, π a = 0) ∧ ∃ f' : Y →+* R ⧸ Ideal.span (s : Set R), I ≤ RingHom.ker f' ∧
      ∀ i, f' (y i) = Ideal.Quotient.mk _ (y' i)

theorem Lifts.exists_span [IsLocalRing A] [IsNoetherianRing A] {I₀ : Ideal Y} {ι : Type} {y : ι → Y} {m} (H : Lifts p I₀ y m)
    (ne : I₀ ≠ ⊤) (φ : A →+* Y) (su : Function.Surjective φ) (x : ι → A) (hx : ∀ i, φ (x i) = y i)
    (hm : maximalIdeal A = .span (insert (p : A) (Set.range x))) (hz : ∀ z : A, ∃ a : ℤ, z - a ∈ maximalIdeal A) :
    ∃ s : Finset A, I₀.comap φ = .span s ∧ s.card ≤ m := by
  classical
  set I := I₀.comap φ
  set 𝔪 := maximalIdeal A
  obtain ⟨k, k0, hk⟩ : ∃ k : ℕ, k ≠ 0 ∧ 𝔪 ^ k ⊓ I ≤ 𝔪 * I := by
    obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul 𝔪 I
    have := hk (k + 1) (by omega)
    simp only [smul_eq_mul, Ideal.mul_top, add_tsub_cancel_left, pow_one] at this
    exact ⟨k + 1, by omega, this.le.trans (Ideal.mul_mono_right inf_le_right)⟩
  have mI : 𝔪 * I ≤ I := Ideal.mul_le.2 fun _ _ _ h => I.mul_mem_left _ h
  set K := 𝔪 * I ⊔ 𝔪 ^ k
  set L := I ⊔ 𝔪 ^ k
  have KL : K ≤ L := sup_le_sup_right mI _
  have Lm : L ≤ 𝔪 := sup_le (le_maximalIdeal (Ideal.comap_ne_top φ ne)) (Ideal.pow_le_self k0)
  have IL (a) (h : φ a ∈ I₀) : Ideal.Quotient.mk L a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left h)
  obtain ⟨f, hf⟩ : ∃ f : Y →+* A ⧸ L, ∀ a, f (φ a) = Ideal.Quotient.mk L a :=
    ⟨φ.liftOfSurjective su ⟨Ideal.Quotient.mk L, fun a h => IL a (by simp [RingHom.mem_ker.1 h])⟩, fun a => RingHom.liftOfRightInverse_comp_apply ..⟩
  have sm : Small p (Ideal.Quotient.factor KL) (𝔪.map (Ideal.Quotient.mk L)) := by
    refine ⟨⟨⟨k, ?_⟩, Ideal.mem_map_of_mem (Ideal.Quotient.mk L) (hm.ge (Ideal.subset_span (.inl rfl)))⟩,
      Ideal.Quotient.factor_surjective KL, ?_⟩
    · rw [← Ideal.map_pow]; exact Ideal.map_mk_eq_bot_of_le le_sup_right
    · rintro ⟨a⟩ ha ⟨z⟩ hz
      have ha : a ∈ 𝔪 := (Ideal.mem_quotient_iff_mem Lm).1 ha
      have hz : z ∈ L := Ideal.Quotient.eq_zero_iff_mem.1 hz
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hz
      exact (Ideal.Quotient.eq_zero_iff_mem (a := a * (u + v))).2
        (mul_add a u v ▸ Submodule.add_mem_sup (Ideal.mul_mem_mul ha hu) (Ideal.mul_mem_left _ _ hv))
  obtain ⟨s, cs, s0, f', I', hf'⟩ := H _ _ _ _ sm f
    (su.forall.2 fun a h => hf a ▸ Ideal.mem_map_of_mem _ fun u => h (u.map φ))
    (fun z h => by obtain ⟨a, rfl⟩ := su z; exact (hf a).trans (IL a h))
    (fun i => Ideal.Quotient.mk K (x i)) fun i => by rw [← hx, hf]; rfl
  have (a) (h : a ∈ s) : ∃ u ∈ I, Ideal.Quotient.mk K u = a := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hz : z ∈ L := Ideal.Quotient.eq_zero_iff_mem.1 (s0 _ h)
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hz
    exact ⟨u, hu, Ideal.Quotient.eq.2 (Ideal.mem_sup_right (by simpa))⟩
  choose! u uI hu using this
  have le : Ideal.span (s.image u : Set A) ≤ I := Ideal.span_le.2 (Finset.forall_mem_image.2 uI)
  refine ⟨s.image u, le_antisymm ?_ le, Finset.card_image_le.trans cs⟩
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := 𝔪) (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) fun z h => ?_
  have e := hom_ext (hm ▸ hz) (f := (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk K)) (g := f'.comp φ) (k := k)
    (by rintro _ (rfl | ⟨i, rfl⟩)
        · simp only [map_natCast]
        · simp only [RingHom.comp_apply, hx, hf'])
    (fun a h => by
      rw [← hm] at h
      rw [RingHom.mem_ker, RingHom.comp_apply, (Ideal.Quotient.eq_zero_iff_mem (I := K)).2 (Ideal.mem_sup_right h), map_zero]) z
  have e : Ideal.Quotient.mk K z ∈ (Ideal.span (s.image u : Set A)).map (Ideal.Quotient.mk K) := by
    refine Ideal.span_le.2 (fun a ha => ?_) (Ideal.Quotient.eq_zero_iff_mem.1 (e.trans (I' h)))
    rw [← hu a ha]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Finset.mem_image_of_mem u ha))
  rw [Ideal.mem_quotient_iff_mem_sup, ← sup_assoc] at e
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 e
  exact add_mem ha (Ideal.mem_sup_right (hk ⟨hc, (I.add_mem_iff_right (sup_le le mI ha)).1 h⟩))

variable [Fact p.Prime]

theorem eq_max [IsLocalRing A] {K : Ideal A} (le : K ≤ maximalIdeal A) (hp : (p : A) ∈ K) (h : ∀ z : A, ∃ a : ℤ, z - a ∈ K) :
    maximalIdeal A = K := by
  refine le_antisymm (fun z hz => ?_) le
  obtain ⟨a, ha⟩ := h z
  refine (K.sub_mem_iff_left ?_).1 ha
  by_cases d : (p : ℤ) ∣ a
  · obtain ⟨c, rfl⟩ := d; simpa using K.mul_mem_right (c : A) hp
  obtain ⟨u, v, e⟩ := (((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).irreducible.coprime_iff_not_dvd).2 d).intCast (R := A)
  refine absurd isUnit_one (show (1 : A) ∈ maximalIdeal A from ?_)
  rw [← e]
  exact add_mem (Ideal.mul_mem_left _ _ (le (by simpa))) (Ideal.mul_mem_left _ _ ((Submodule.sub_mem_iff_right _ hz).1 (le ha)))

theorem Lifts.isCut [IsCNL Y] [Algebra ℤ_[p] Y] {I : Ideal Y} {ι : Type} [Finite ι] {y : ι → Y} {m d} (H : Lifts p I y m)
    (ne : I ≠ ⊤) (hp : (p : Y) ∈ maximalIdeal Y) (hy : ∀ i, y i ∈ maximalIdeal Y)
    (gen : ∀ z : Y, ∃ a : ℤ, z - a ∈ Ideal.span (insert (p : Y) (Set.range y)) ⊔ maximalIdeal Y ^ 2)
    (c : m + d ≤ Nat.card ι) : IsCut p I d := by
  let e := Finite.equivFin ι
  obtain ⟨φ, hφ⟩ := exists_eval (R := ℤ_[p]) (maximalIdeal Y) (y ∘ e.symm) fun _ => hy _
  let A := MvPowerSeries (Fin (Nat.card ι)) ℤ_[p]
  let x : ι → A := MvPowerSeries.X ∘ e
  have hx (i) : φ.toRingHom (x i) = y i := (hφ _).trans (by simp)
  have hz (z : A) : ∃ a : ℤ, z - a ∈ Ideal.span (insert (p : A) (Set.range x)) := by
    obtain ⟨a, -, h⟩ := PadicInt.exists_mem_range (MvPowerSeries.constantCoeff z)
    rw [PadicInt.maximalIdeal_eq_span_p] at h
    obtain ⟨c, h⟩ := Ideal.mem_span_singleton'.1 h
    refine ⟨a, (Ideal.mem_span_insert' ..).2 ⟨-MvPowerSeries.C c, ?_⟩⟩
    rw [e.surjective.range_comp, ← CA.ker_constantCoeff]
    simp [A, h]
  have hm := eq_max (Ideal.span_le.2 (by
    rintro _ (rfl | ⟨i, rfl⟩) u
    · exact PadicInt.p_nonunit (p := p) (by simpa using u.map MvPowerSeries.constantCoeff)
    · simpa [x, A] using u.map MvPowerSeries.constantCoeff)) (Ideal.subset_span (.inl rfl)) hz
  have le : Ideal.span (insert (p : Y) (Set.range y)) ≤ maximalIdeal Y :=
    Ideal.span_le.2 (Set.insert_subset hp (Set.range_subset_iff.2 hy))
  have e2 := eq_max (sup_le le (Ideal.pow_le_self two_ne_zero)) (Ideal.mem_sup_left (Ideal.subset_span (.inl rfl))) gen
  have em : (maximalIdeal A).map φ.toRingHom = maximalIdeal Y := by
    rw [hm, Ideal.map_span, Set.image_insert_eq, map_natCast, ← Set.range_comp, show φ.toRingHom ∘ x = y from funext hx]
    exact le.antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _)
      (by rw [smul_eq_mul, ← pow_two]; exact e2.le))
  have su : Function.Surjective φ.toRingHom := by
    have : IsHausdorff ((maximalIdeal A).map φ.toRingHom) Y := em ▸ inferInstance
    refine surjective_of_mk_map_comp_surjective (I := maximalIdeal A) _ (Ideal.Quotient.mk_surjective.forall.2 fun z => ?_)
    obtain ⟨a, h⟩ := gen z
    exact ⟨a, (Ideal.Quotient.eq.2 (by rw [map_intCast]; exact em.ge (e2.ge h))).symm⟩
  obtain ⟨s, h1, h2⟩ := H.exists_span ne _ su x hx hm fun z => (hz z).imp fun _ h => hm.ge h
  exact ⟨_, _, s, su, h1, by omega⟩

end ArtinAllFields.Gal.Pres
