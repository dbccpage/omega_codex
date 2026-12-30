import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability.CompleteNoetherian
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.RigidSpaces.FFinite
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter Topology
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev}
  {A A' R R' : Type} [CommRing A] [CommRing A'] [CommRing R] [CommRing R'] {P : GPt F n R}

namespace Univ

theorem nil_of_loc [IsLocalRing R] (h : IsLocPt b S P) (f : R →+* R') {m : ℕ} (l : maximalIdeal R ^ m ≤ RingHom.ker f) :
    IsNilPt b S (P.map f) := by
  let _ := f.toAlgebra
  have N {x} (a : x ∈ maximalIdeal R) : IsNilpotent (f x) := ⟨m, by simpa using l (Ideal.pow_mem_pow a m)⟩
  have C {u : F.G → R} (c : IsCont R u) : IsCont ℤ fun g => f (u g) := isCont_int_iff.2 ((IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    (isCont_self_iff.1 c m g).mono fun _ a => (RingHom.sub_mem_ker_iff f).1 (l a))
  exact { h.1.map (.id R) le_rfl f fun _ => rfl with
    cont_y := fun i k => C (h.cont_y i k), cont_e := fun j => C (h.cont_e j)
    nil_p := by simpa using N h.2
    nil := fun c => by simpa [map_o] using N (h.3 c) }

theorem Good.dense (h : Good b S P) (B : Subring R) (hB : ∀ c, P.coord c ∈ B) (m : ℕ) (y : R) : ∃ z ∈ B, y - z ∈ oIdeal b P ^ m := by
  induction m generalizing y with
  | zero => exact ⟨0, B.zero_mem, by simp⟩
  | succ m ih =>
    choose z hz H using ih
    obtain ⟨a, ha⟩ := h.nat y
    obtain ⟨r, c, u, e⟩ := Submodule.mem_span_set'.1 ha
    refine ⟨a.1 + ∑ i, z (c i) * u i, add_mem (natCast_mem _ _) (sum_mem fun i _ => mul_mem (hz _) ?_), ?_⟩
    · obtain ⟨_, rfl | ⟨c, rfl⟩⟩ := u i
      exacts [natCast_mem _ _, sub_mem (hB c) (o_mem _ _)]
    · simp only [← sub_sub, ← e, ← Finset.sum_sub_distrib, smul_eq_mul, ← sub_mul, pow_succ]
      exact sum_mem fun i _ => Ideal.mul_mem_mul (H _) (Ideal.subset_span (u i).2)

theorem exists_fg [Algebra A R] (h : IsPt b S A P) : ∃ N : Submodule A R, N.FG ∧ 1 ∈ N ∧ ∀ c, P.coord c ∈ N := by
  have m (x : R) : ∀ᶠ s : Finset R in atTop, x ∈ Submodule.span A (s : Set R) := (ev_mem x).mono fun _ a => Submodule.subset_span a
  have c {u : F.G → R} (c : IsCont A u) : ∀ᶠ s : Finset R in atTop, ∀ g, u g ∈ Submodule.span A (s : Set R) := by
    obtain ⟨_, ⟨s, rfl⟩, a, -⟩ := c
    exact (eventually_ge_atTop s).mono fun t l g => Submodule.span_mono (Finset.coe_subset.2 l) (a g)
  obtain ⟨s, o, t, y, e, k, η⟩ := ((m 1).and <| (eventually_all.2 fun j => m (P.t j)).and <|
    (eventually_all.2 fun i => eventually_all.2 fun k => c (h.cont_y i k)).and <| (eventually_all.2 fun j => c (h.cont_e j)).and <|
    ((eventually_all_finset S.primes).2 fun v _ => eventually_all.2 fun i => eventually_all.2 fun k => m (P.k v i k)).and <|
    (eventually_all_finset S.primes).2 fun v _ => eventually_all.2 fun i => m (P.η v i)).exists
  exact ⟨_, ⟨s, rfl⟩, o, coord_mem h (Submodule.zero_mem _) o t y e k η⟩

theorem exists_local [IsCNL A] [Algebra A R] [Nontrivial R] (h : IsPt b S A P) {N : Ideal R} (hN : N ≤ nilradical R) {u : Coord F n → A}
    (e : ∀ c, P.coord c - algebraMap A R (u c) ∈ N) : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (i : A →+* B) (j : B →+* R) (Q : GPt F n B),
      IsLocalHom i ∧ (∀ a, j (i a) = algebraMap A R a) ∧ IsPt b S B Q ∧ Q.map j = P := by
  obtain ⟨M, fg, o, hM⟩ := exists_fg h
  obtain ⟨s, hs, sp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A) (Set.range fun c => P.coord c - algebraMap A R (u c))).1
    (fg.of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun c => M.sub_mem (hM c) (Algebra.algebraMap_eq_smul_one (A := R) (u c) ▸ M.smul_mem _ o))))
  have sN : (s : Set R) ⊆ N := hs.trans (Set.range_subset_iff.2 e)
  let B := Algebra.adjoin A (s : Set R)
  have fin : Module.Finite A B := Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet fun x m => integral_of_nil (hN (sN m))
  have mem (c) : P.coord c ∈ B := by
    simpa using B.add_mem (Algebra.span_le_adjoin A _ (sp.le (Submodule.subset_span ⟨c, rfl⟩))) (B.algebraMap_mem (u c))
  have le : B ≤ (⊥ : Subalgebra A (R ⧸ N)).comap (Ideal.Quotient.mkₐ A N) := Algebra.adjoin_le fun x m => by
    rw [SetLike.mem_coe, Subalgebra.mem_comap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 (sN m)]; exact zero_mem _
  have : IsLocalRing B := .of_isUnit_or_isUnit_one_sub_self fun x => by
    obtain ⟨a, e⟩ := Algebra.mem_bot.1 ((Subalgebra.mem_comap ..).1 (le x.2))
    have nl : IsNilpotent (x - algebraMap A B a) := (IsNilpotent.map_iff (f := B.val) Subtype.val_injective).1 (hN (Ideal.Quotient.eq.1 e.symm))
    refine (isUnit_or_isUnit_one_sub_self a).imp (fun u => ?_) fun u => ?_
    · simpa using nl.isUnit_add_left_of_commute (u.map (algebraMap A B)) (.all _ _)
    · simpa using nl.neg.isUnit_add_left_of_commute (u.map (algebraMap A B)) (.all _ _)
  have fi := RingHom.finite_algebraMap.2 fin
  have lo : IsLocalHom (algebraMap A B) := ((local_hom_TFAE _).out 1 3).2 (Ideal.le_radical.trans (radical_map_maximalIdeal fi.to_isIntegral).le)
  have q : IsPt b S A (.ofCoord fun c => (⟨_, mem c⟩ : B)) := pt_of_sep (fun _ : Unit => B.val.toRingHom) (fun _ _ e => Subtype.ext (e ())) (fun _ => h)
    fun _ c => .of_injective B.val.toLinearMap Subtype.val_injective (c ())
  exact ⟨B, _, isCNL_of_finite_of_isLocalRing _ fi, _, B.val, _, lo, fun _ => rfl, q.map (algebraMap A B) (IsCont.jacobson_le _) (.id _) fun _ => rfl, rfl⟩

def toDer [Algebra A R] {s d} (hd : d ∈ Der (algebraMap A R) s) : Derivation ℤ A R :=
  .mk' (AddMonoidHom.mk' d hd.1).toIntLinearMap fun a b => by simpa [Algebra.smul_def] using hd.2.1 a b

variable (p A) in
theorem isFFinite [IsCNL A] [ResFin p A] : FFinite p A := by
  have : Finite (ResidueField A) := by
    have := ResFin.finite p A
    rwa [ringJacobson_eq_maximalIdeal] at this
  exact .of_completeNoetherianLocal p A

theorem der_fg [h : FFinite p A] [Algebra A R] (hp : IsNilpotent (p : R)) (d : Derivation ℤ A R) : ∃ N : Submodule A R, N.FG ∧ (∀ a, d a ∈ N) ∧
    ∀ (I : Ideal A) (m : ℕ), ∀ a ∈ I ^ (m + 1), d a ∈ I ^ m • N := by
  obtain ⟨s, hs⟩ := h.out
  let N := Submodule.span A (d '' s)
  have K (m : ℕ) (a) : ∃ r, d a - p ^ m * r ∈ N := by
    induction m generalizing a with
    | zero => exact ⟨d a, by simp⟩
    | succ m ih =>
      choose r H using ih
      have ha := hs.ge (Subring.mem_top a)
      induction ha using Subring.closure_induction with
      | mem x hx =>
        obtain hx | ⟨x, y, rfl⟩ := hx
        · exact ⟨0, Submodule.subset_span ⟨x, hx, by simp⟩⟩
        · refine ⟨x ^ (p - 1) • r x + r y, ?_⟩
          convert N.smul_mem p (N.add_mem (N.smul_mem (x ^ (p - 1)) (H x)) (H y)) using 1
          simp [Algebra.smul_def]; ring
      | zero => exact ⟨0, by simp⟩
      | one => exact ⟨0, by simp⟩
      | add x y _ _ a c => obtain ⟨u, a⟩ := a; obtain ⟨v, c⟩ := c; exact ⟨u + v, by convert N.add_mem a c using 1; rw [map_add]; ring⟩
      | neg x _ a => obtain ⟨u, a⟩ := a; exact ⟨-u, by convert N.neg_mem a using 1; rw [map_neg]; ring⟩
      | mul x y _ _ a c =>
        obtain ⟨u, a⟩ := a; obtain ⟨v, c⟩ := c
        exact ⟨y • u + x • v, by convert N.add_mem (N.smul_mem y a) (N.smul_mem x c) using 1; simp only [d.leibniz, Algebra.smul_def]; ring⟩
  have all (a) : d a ∈ N := by obtain ⟨m, e⟩ := hp; simpa [e] using K m a
  refine ⟨N, Submodule.fg_span (s.finite_toSet.image _), all, fun I m => ?_⟩
  induction m with
  | zero => simp [all]
  | succ m ih =>
    intro a ha
    rw [pow_succ'] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) fun _ _ a c => by rw [map_add]; exact add_mem a c
    rw [d.leibniz]
    exact add_mem (by rw [pow_succ', mul_smul]; exact Submodule.smul_mem_smul hx (ih y hy)) (Submodule.smul_mem_smul hy (all x))

theorem closed_ker [Algebra A R] [IsNoetherianRing A] (h : IsFlagged S A P) : IsClosed ((hom h).ker.map F.G.subtype : Set (𝔾 p)) := by
  refine F.K.isClosed.isClosedMap_subtype_val ((hom h).ker : Set F.G) ?_
  rw [coe_ker]
  exact (isClosed_iInter fun i => isClosed_iInter fun k => (h.cont_y i k).isClosed_eq (.const _)).inter (isClosed_iInter fun j => (h.cont_e j).isClosed_zero)

theorem prime_mem {w : Place p} : F.prime w ∈ S.primes ↔ w ∈ S := by
  rw [S.mem_primes, ← F.mover_smul]
  exact ⟨fun a => by simpa using S.isLevel.stable _ (inv_mem (F.mover_mem w)) _ a, S.isLevel.stable _ (F.mover_mem w) _⟩

theorem not_wild {w : F.Prime} (h : w ∉ S.primes) : ¬ Wild w := fun a => h (S.mem_primes.2 (S.isLevel.2 a))

theorem tamePrimeCount_sdiff {J J' : Finset F.Prime} (l : J' ⊆ J) : tamePrimeCount (J \ J') + tamePrimeCount J' = tamePrimeCount J := by
  simp only [tamePrimeCount, Finset.card_filter, Finset.sum_sdiff l]

end Univ
end ArtinAllFields.Gal
