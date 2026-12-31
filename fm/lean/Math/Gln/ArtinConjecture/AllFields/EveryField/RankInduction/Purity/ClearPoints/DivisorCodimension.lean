import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ClearPoints
open LocalRingUniversalProperty
variable {R : Type} [CommRing R] {I J 𝔭 𝔰 : Ideal R}

theorem codim_le_one [𝔭.IsPrime] (l : I ≤ 𝔭) : codim I 𝔭 ≤ 1 ↔ ∀ a b : Ideal R, a.IsPrime → b.IsPrime → I ≤ a → a < b → ¬ b < 𝔭 := by
  have pr {a : Ideal R} (_ : a.IsPrime) (l : I ≤ a) : ∃ x : Ideal (R ⧸ I), x.IsPrime ∧ x.comap (Ideal.Quotient.mk I) = a :=
    ⟨_, Ideal.isPrime_map_quotientMk_of_isPrime l, Ideal.comap_map_mk l⟩
  have lt (x y : Ideal (R ⧸ I)) : x.comap (Ideal.Quotient.mk I) < y.comap (Ideal.Quotient.mk I) ↔ x < y :=
    (Ideal.orderEmbeddingOfSurjective _ Ideal.Quotient.mk_surjective).lt_iff_lt
  obtain ⟨x, _, rfl⟩ := pr ‹_› l
  have z (y : Ideal (R ⧸ I)) [y.IsPrime] : y.height < (1 : ℕ) ↔ ∀ a : Ideal _, a.IsPrime → ¬ a < y := by simpa using Ideal.height_le_iff (p := y) (n := 0)
  rw [codim, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective, ← Nat.cast_one, Ideal.height_le_iff]
  refine ⟨fun h a b pa pb l ab bx => ?_, fun h b _ bx => (z b).2 fun a _ ab =>
    h _ _ inferInstance inferInstance (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)) ((lt _ _).2 ab) ((lt _ _).2 bx)⟩
  obtain ⟨b, pb', rfl⟩ := pr pb (l.trans ab.le)
  obtain ⟨a, pa', rfl⟩ := pr pa l
  exact (z b).1 (h b pb' ((lt _ _).1 bx)) a pa' ((lt _ _).1 ab)

theorem principal {A : Type} [CommRing A] [IsRegularLocalRing A] [IsDomain A] {φ : R →+* A} (g : IsGerm I 𝔰 φ) (q : 𝔭.IsPrime) (ge : I ≤ 𝔭) (le : 𝔭 ≤ 𝔰) (c : codim I 𝔭 ≤ 1) :
    ∃ f ∈ 𝔭.map φ, 𝔭.map φ ≤ .span {f} := by
  by_cases z : 𝔭.map φ = ⊥
  · exact ⟨0, zero_mem _, by simp [z]⟩
  have : UniqueFactorizationMonoid A := by apply ArtinAllFields.RegularLocalRings.ufd
  obtain ⟨f, m, pr⟩ := (g.isPrime q ge le).exists_mem_prime_of_ne_bot z
  have := (Ideal.span_singleton_prime pr.1).2 pr
  refine ⟨f, m, Ideal.map_le_iff_le_comap.2 (not_not.1 fun n => (codim_le_one ge).1 c _ ((Ideal.span {f}).comap φ) (RingHom.ker_isPrime φ) inferInstance (fun _ => g.zero)
    (lt_of_le_not_ge (Ideal.ker_le_comap _) fun h => ?_) (lt_of_le_not_ge (fun r h => (g.mem_prime q ge le).1 ((Ideal.span_singleton_le_iff_mem _).2 m h)) n))⟩
  obtain ⟨r, u, un, rfl⟩ := g.assoc f
  exact pr.1 (mul_eq_zero_of_right _ (h (Ideal.mem_span_singleton.2 (un.mul_left_dvd.2 dvd_rfl))))

theorem tan_line {O : Type} [CommRing O] [Algebra O R] (r : RegAt I 𝔭) (c : codim I 𝔭 ≤ 1) {d d' x y} (hd : d ∈ Tan (Ideal.Quotient.mkₐ O 𝔭) I) (hd' : d' ∈ Tan (Ideal.Quotient.mkₐ O 𝔭) I)
    (hx : x ∈ 𝔭) (hy : y ∈ 𝔭) (a : d x ≠ 0) (b : d y = 0) : d' y = 0 := by
  obtain ⟨A, _, _, _, φ, g⟩ := exists_germ r
  have q := g.prime
  obtain ⟨f, m, gen⟩ := principal g q r.le le_rfl c
  obtain ⟨w, u, un, rfl⟩ := g.assoc f
  have m := (g.mem_prime q r.le le_rfl).1 ((Ideal.unit_mul_mem_iff_mem _ un).1 m)
  have k {x} (hx : x ∈ 𝔭) : ∃ P : Prop, ∀ d ∈ Tan (Ideal.Quotient.mkₐ O 𝔭) I, d x = 0 ↔ P ∨ d w = 0 := by
    have : u * φ w ∈ (I ⊔ .span {w}).map φ := Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self w)))
    obtain ⟨v, n, s, e⟩ := (sat_sup q).1 ((g.mem_map le_sup_left).1 ((Ideal.span_singleton_le_iff_mem _).2 this (gen (Ideal.mem_map_of_mem _ hx))))
    refine ⟨Ideal.Quotient.mk 𝔭 s = 0, fun d hd => ?_⟩
    have := hd.2 _ e
    rw [map_sub, sub_eq_zero, hd.1, hd.1] at this
    simpa [Ideal.Quotient.eq_zero_iff_mem.2 hx, Ideal.Quotient.eq_zero_iff_mem.2 m, mt Ideal.Quotient.eq_zero_iff_mem.1 n] using this.congr_left (z := 0)
  obtain ⟨P, e⟩ := k hx
  obtain ⟨Q, e'⟩ := k hy
  exact (e' _ hd').2 (.inl (((e' _ hd).1 b).resolve_right fun z => a ((e _ hd).2 (.inr z))))

theorem codim_one (r : RegAt I 𝔰) (l : I ≤ J) (l' : J ≤ 𝔰) (q : 𝔭.IsPrime) (ge : I ≤ 𝔭) (le : 𝔭 ≤ 𝔰) (c : codim I 𝔭 ≤ 1) :
    ∃ x : Ideal R, x.IsPrime ∧ J ≤ x ∧ x ≤ 𝔰 ∧ 𝔭 ≤ x ∧ codim J x ≤ 1 := by
  obtain ⟨A, _, _, _, φ, g⟩ := exists_germ r
  obtain ⟨f, m, gen⟩ := principal g q ge le c
  obtain ⟨x, mi, lx⟩ := Ideal.exists_minimalPrimes_le (I := J.map φ ⊔ .span {f}) (J := IsLocalRing.maximalIdeal A)
    (g.max ▸ sup_le (Ideal.map_mono l') ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.map_mono le m)))
  have := mi.1.1
  obtain ⟨a, b⟩ := sup_le_iff.1 mi.1.2
  have s : x.comap φ ≤ 𝔰 := fun r m => not_not.1 (mt g.unit.2 (lx m))
  refine ⟨_, inferInstance, Ideal.map_le_iff_le_comap.1 a, s, Ideal.map_le_iff_le_comap.1 (gen.trans b), (codim_le_one (Ideal.map_le_iff_le_comap.1 a)).2 fun u v pu pv j uv vx => ?_⟩
  have k {u v : Ideal R} (pu : u.IsPrime) (j : J ≤ u) (uv : u < v) (s : v ≤ 𝔰) : (u.map φ).IsPrime ∧ u.map φ < v.map φ :=
    ⟨g.isPrime pu (l.trans j) (uv.le.trans s), lt_of_le_not_ge (Ideal.map_mono uv.le) fun h => uv.not_ge fun r m =>
      (g.mem_prime pu (l.trans j) (uv.le.trans s)).1 (h (Ideal.mem_map_of_mem _ m))⟩
  have k1 := k pu j uv (vx.le.trans s)
  have k2 := k pv (j.trans uv.le) vx s
  exact (codim_le_one a).1 (Ideal.map_height_le_one_of_mem_minimalPrimes mi) _ _ k1.1 k2.1 (Ideal.map_mono j) k1.2 (k2.2.trans_le Ideal.map_comap_le)

end ArtinAllFields.EF.RankInduction₂.Purity₃.ClearPoints
