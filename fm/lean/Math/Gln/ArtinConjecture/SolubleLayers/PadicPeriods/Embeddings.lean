import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups
namespace ArtinSoluble.P
open PadicHodge
variable (p : ℕ) [hp : Fact p.Prime] (f : ℕ) [NeZero f]

theorem exists_root_orbit {n : ℕ} [NeZero n] (hn : n.Coprime p) : ∃ ξ : Qp p, IsPrimitiveRoot ξ n ∧
    (∀ s : Γ p, ∃ k, s ξ = ξ ^ p ^ k) ∧ ∀ k, ∃ s : Γ p, s ξ = ξ ^ p ^ k := by
  have : Algebra.IsAlgebraic ℚ ArtinSoluble.Qb := AlgebraicClosure.isAlgebraic ℚ
  have j : ArtinSoluble.Qb →+* Qp p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨v, hv⟩ : ∃ v : QPlace, PadicHodge.Ind j v.ideal := ((PadicHodge.trans p).ind j).elim fun _ h => ⟨⟨_, h.1⟩, h.2.2⟩
  have ch : v.char = p := v.char_eq_of_mem hp.out ((hv _).2 (by simpa using Log.norm_p_lt (p := p)))
  have mem (x : GQ) : x ∈ v.D ↔ ∃ s, PadicHodge.res j s = x := by
    rw [QPlace.D_eq]; exact (SetLike.ext_iff.1 ((PadicHodge.trans p).range _ _ hv) x).symm
  have com (s x) : j (PadicHodge.res j s x) = s (j x) := res_spec j s x
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ArtinSoluble.Qb n
  obtain ⟨φ, hφ⟩ := v.exists_isFrob
  have pw (k : ℕ) : (φ⁻¹ ^ k) ζ = ζ ^ p ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, hφ.inv_apply_root (ch ▸ hn) hζ.1, map_pow, ih, ch, pow_succ, pow_mul]
  refine ⟨j ζ, hζ.map_of_injective j.injective, fun s => ?_, fun k => ((mem _).1 (pow_mem (inv_mem hφ.mem_D) k)).imp fun s e => ?_⟩
  · obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((GQ.isLocallyConstant_apply ζ).isOpen_fiber ζ) rfl
    obtain ⟨g, hg⟩ : ∃ g : GQ, PadicHodge.res j s = g := ⟨_, rfl⟩
    obtain ⟨k, i, hi, e⟩ := hφ.generates (U := U.toSubgroup) U.isOpen (inv_mem ((mem g).2 ⟨s, hg⟩))
    have : (φ ^ k) (i (g ζ)) = ζ := hU ((QuotientGroup.eq_one_iff (φ ^ k * i * g)).1 (by simp [← e]))
    rw [QPlace.apply_root_of_mem_I hi (ch ▸ hn) (hζ.map_of_injective g.injective).1] at this
    exact ⟨k, by rw [← com, hg, ← map_pow, ← pw, inv_pow]; exact congrArg j ((φ ^ k).eq_symm_apply.2 this)⟩
  · rw [← com, e, ← map_pow, ← pw]

theorem exists_overHom : ∃ d : Γ p →* Multiplicative (ZMod f), Function.Surjective d ∧ ∀ s τ, Over f s τ ↔ d s = .ofAdd τ := by
  have pos (k) := Nat.one_le_pow k p hp.out.pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (pos f)
  have : NeZero n := ⟨by have := Nat.one_lt_pow (NeZero.ne f) hp.out.one_lt; omega⟩
  obtain ⟨ξ, hξ, h1, h2⟩ := exists_root_orbit p (n := n) ((Nat.coprime_pow_right_iff (NeZero.pos f) _ _).1 (by simp [hn]))
  have fix : ξ ^ p ^ f = ξ := by rw [hn, pow_succ, hξ.1, one_mul]
  have md (k : ℕ) : ξ ^ p ^ (k : ZMod f).val = ξ ^ p ^ k := by
    simpa using Function.IsPeriodicPt.iterate_mod_apply (f := (· ^ p)) (x := ξ) (n := f) (by simpa [Function.IsPeriodicPt, Function.IsFixedPt]) k
  have inj {a b : ZMod f} (e : ξ ^ p ^ a.val = ξ ^ p ^ b.val) : a = b := by
    have lt (a : ZMod f) : p ^ a.val - 1 < n := by have := Nat.pow_lt_pow_right hp.out.one_lt a.val_lt; have := pos a.val; omega
    exact ZMod.val_injective _ (Nat.pow_right_injective hp.out.two_le (Nat.sub_one_cancel (pos _) (pos _)
      (hξ.pow_inj (lt a) (lt b) (by simp only [pow_sub₀ _ (hξ.ne_zero (NeZero.ne n)) (pos _), e]))))
  choose k hk using h1
  refine ⟨.mk' (fun s => .ofAdd (k s : ZMod f)) fun s t => (inj ?_).trans (Nat.cast_add _ _),
    fun τ => (h2 τ.toAdd.val).imp fun s e => inj ((md _).trans ((hk s).symm.trans e)),
    fun s τ => ⟨fun e => inj ((md _).trans ((hk s).symm.trans (e ξ fix))), fun (e : (k s : ZMod f) = τ) x hx => ?_⟩⟩
  · refine (md _).trans ?_
    rw [md, ← hk, AlgEquiv.mul_apply, hk, map_pow, hk, pow_add, pow_mul]
  rcases eq_or_ne x 0 with rfl | x0
  · simp [hp.out.ne_zero]
  obtain ⟨i, -, rfl⟩ := hξ.eq_pow_of_pow_eq_one ((mul_eq_right₀ x0).1 (by rwa [← pow_succ, ← hn]))
  rw [pow_right_comm, ← e, md, map_pow, hk]

variable {p f} in
theorem IsExt.exists_embeddings_over {H : Subgroup (Γ p)} (h : IsExt f H) : ∃ r, f * r = H.index ∧
    ∀ τ, ∃ s : Fin r → Γ p, (∀ i, Over f (s i) τ) ∧ (∀ i j, (s i)⁻¹ * s j ∈ H → i = j) ∧ ∀ t, Over f t τ → ∃ i, (s i)⁻¹ * t ∈ H := by
  obtain ⟨d, sur, hd⟩ := exists_overHom p f
  have := H.quotient_finite_of_isOpen h.1
  have := H.finiteIndex_of_finite_quotient
  refine ⟨Nat.card (d.ker ⧸ H.subgroupOf d.ker), ?_, fun τ => ?_⟩
  · rw [← Subgroup.relIndex_mul_index (K := d.ker) fun g hg => (hd g 0).1 (h.2 g hg), mul_comm]
    exact congrArg _ ((Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective d sur).toEquiv).trans (Nat.card_zmod f)).symm
  obtain ⟨a, ha⟩ := sur (.ofAdd τ)
  have e := (Finite.equivFin (d.ker ⧸ H.subgroupOf d.ker)).symm
  choose s hs using fun i => QuotientGroup.mk_surjective (e i)
  refine ⟨fun i => a * s i, fun i => by rw [hd, map_mul, ha, (s i).2, mul_one], fun i j k => e.injective ?_, fun t ht => ?_⟩
  · simpa [← hs, QuotientGroup.eq, Subgroup.mem_subgroupOf, mul_assoc] using k
  · refine (e.surjective (QuotientGroup.mk ⟨a⁻¹ * t, by simp [ha, (hd t τ).1 ht]⟩)).imp fun i k => ?_
    simpa [← hs, QuotientGroup.eq, Subgroup.mem_subgroupOf, mul_assoc] using k

end ArtinSoluble.P
