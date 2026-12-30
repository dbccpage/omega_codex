import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.CoreRegularity
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.GenericComponentSpan
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {𝔶 𝔶' 𝔭 : Ideal (𝒰 O D.K n)} {𝔠 𝔠' : Cond D.K} {b j : ℕ}

structure IsUnobstructed₃ (𝔶 : Ideal (𝒰 O D.K n)) (S : D.K.Lev) : Prop where
  ge : core O n D S ≤ 𝔶
  smooth : SmoothAt (toLoc O D.K n) (locs O D.K n) (sols O n S) 𝔶

theorem locus_congr (h : 𝔠.ideal O (uS O D.K n).toLoc = 𝔠'.ideal O (uS O D.K n).toLoc) : 𝔠.locus 𝔶 S = 𝔠'.locus 𝔶 S := by
  simp only [Cond.locus, Cond.all, FlaggedLoci.diag_ideal, h]
structure Cond.Std (𝔠 : Cond D.K) (n b : ℕ) : Prop where
  wt : ∀ v, ∀ i ≤ n, 𝔠.wt v i = (blk D b).wt v i
  tie : ∀ v ∈ 𝔠.tie, v ∈ DistinguishedWildPrimes D ∧ Odd n ∧ ¬ 𝔠.modp ∧ (b + 2 * D.b ≤ n / 2 ∨ n / 2 < b)

theorem FlaggedLoci.blk_wt {v i h} : (blk D b).wt v i = some h ↔
    (v ∈ DistinguishedWildPrimes D ∧ b ≤ i ∧ i < b + (2 * D.b + 1)) ∧ (if up v.1 then 1 else -1) * D.κ * (D.b + b - i : ℤ) = h := by
  simp only [blk, Option.ite_none_right_eq_some, Option.some_inj]

theorem Cond.Std.valid (h : 𝔠.Std n b) : 𝔠.Valid n := by
  refine ⟨fun v i hi k hk x e e' => ?_, fun v m => ?_⟩
  · have d {i x} (hi : i ≤ n) (e : 𝔠.wt v i = some x) : (D.κ : ℤ) ∣ x := by
      rw [h.wt v i hi, FlaggedLoci.blk_wt] at e; rw [← e.2]; exact (dvd_mul_left ..).mul_right _
    have := Int.le_of_dvd one_pos ((dvd_add_right (d hi e)).1 (d hk e'))
    have := D.two_le_κ
    omega
  obtain ⟨-, o, a, c⟩ := h.tie v m
  refine ⟨o, a, fun i hi => ?_⟩
  rw [Nat.odd_iff] at o
  rw [h.wt v _ (by omega), h.wt v _ (by omega)]
  by_contra! e
  obtain ⟨_, x⟩ := Option.ne_none_iff_exists'.1 e.1
  obtain ⟨_, y⟩ := Option.ne_none_iff_exists'.1 e.2
  have := (FlaggedLoci.blk_wt.1 x).1.2
  have := (FlaggedLoci.blk_wt.1 y).1.2
  omega

theorem FlaggedLoci.mem_core {r} (h : Cond.Eqn O (.diag { zero := .univ, modp := True }) (uS O D.K n).toLoc r) : r ∈ core O n D S :=
  Ideal.mem_sup_left (Ideal.mem_sup_right h.mem)

theorem Cond.Std.le_core (h : 𝔠.Std n b) : 𝔠.ideal O (uS O D.K n).toLoc ≤ core O n D S := by
  have d {v} (m : v ∈ DistinguishedWildPrimes D) (g i) : (uS O D.K n).δ v g i - 1 ∈ core O n D S := Ideal.mem_sup_right (Ideal.subset_span ⟨v, m, g, i, rfl⟩)
  have off (v g) {i k : Fin (n + 1)} (e : i.1 ≠ k) : ((uS O D.K n).c v g).y i k ∈ core O n D S := FlaggedLoci.mem_core (.cut v g i k (FlaggedLoci.across_univ e))
  refine Ideal.span_le.2 fun r e => ?_
  cases e with
  | w => exact FlaggedLoci.mem_core .w
  | tri v g i k a => exact FlaggedLoci.mem_core (.tri v g i k a)
  | chr v g i => exact FlaggedLoci.mem_core (.chr v g i)
  | tors v g j a => exact FlaggedLoci.mem_core (.tors v g j a)
  | wt v g i x a _ =>
    rw [h.wt v i i.is_le, FlaggedLoci.blk_wt] at a
    have := sub_mem (d a.1.1 g i) (FlaggedLoci.mem_core (.modp _ trivial (FlaggedLoci.eps_mem (O := O) g.1 x)))
    rwa [map_sub, map_one, sub_sub_sub_cancel_right] at this
  | zero j _ => exact FlaggedLoci.mem_core (.zero j trivial)
  | cut v g i k a => exact off v g (FlaggedLoci.across_ne a)
  | half v g i k _ a => exact off v g (FlaggedLoci.across_ne a)
  | tie v g i k a =>
    obtain ⟨m, o, -⟩ := h.tie v a
    rw [Nat.odd_iff] at o
    rcases eq_or_ne i k with rfl | e
    · have x (i) := add_mem (FlaggedLoci.mem_core (.chr v g i)) (d m g i)
      have := sub_mem (x (sh 0 i)) (x (sh (n / 2 + 1) i))
      rwa [sub_add_sub_cancel, sub_add_sub_cancel, sub_sub_sub_cancel_right] at this
    · refine Ideal.sub_mem _ (off v g ?_) (off v g ?_) <;> rw [FlaggedLoci.sh_val, FlaggedLoci.sh_val] <;> omega
  | modp a _ c => exact FlaggedLoci.mem_core (.modp a trivial c)

theorem FlaggedLoci.tied_le (o : Odd n) (h : b + 2 * D.b ≤ n / 2) (Z) {c c'} (e : c = 0 ∧ c' = n / 2 + 1 ∨ c = n / 2 + 1 ∧ c' = 0)
    {R : Type} [CommRing R] [Algebra O R] (P : Loc D.K n R) :
    Cond.ideal O { blk D (c + b) with tie := DistinguishedWildPrimes D, zero := Z } P ≤ Cond.ideal O { blk D (c' + b) with tie := DistinguishedWildPrimes D, zero := Z } P := by
  have l {r} (h : Cond.Eqn O { blk D (c' + b) with tie := DistinguishedWildPrimes D, zero := Z } P r) := h.mem
  refine Ideal.span_le.2 fun r h => ?_
  cases h with
  | w => exact l .w
  | tri v g i k h => exact l (.tri v g i k h)
  | chr v g i => exact l (.chr v g i)
  | tors v g j h => exact l (.tors v g j h)
  | zero j h => exact l (.zero j h)
  | cut v g i k h => exact l (.cut v g i k h)
  | half v g i k a b => exact l (.half v g i k a b)
  | tie v g i k a => exact l (.tie v g i k a)
  | modp a b c => exact l (.modp a b c)
  | wt v g i x a hg =>
    obtain ⟨⟨m, a, a'⟩, hx⟩ := FlaggedLoci.blk_wt.1 a
    rw [Nat.odd_iff] at o
    obtain ⟨k, hk⟩ : ∃ k : Fin (n / 2 + 1), i = c + k := ⟨⟨i - c, by omega⟩, by simp only; omega⟩
    have hi : i = sh c k := Fin.ext (hk.trans (sh_val k (by omega)).symm)
    have w := l (.wt v g (sh c' k) x (FlaggedLoci.blk_wt.2 (by
      rw [sh_val k (by omega), ← hx]; exact ⟨⟨m, by omega, by omega⟩, by congr 1; omega⟩)) hg)
    have t := l (.tie v g k k m)
    rw [SetLike.mem_coe, hi]
    simp only [← Ideal.Quotient.eq, fun i => Ideal.Quotient.eq.2 (l (.chr v g i))] at w t ⊢
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [t.trans w, t.symm.trans w]

theorem tied_eq (o : Odd n) (h : b + 2 * D.b ≤ n / 2) : (tied D (n / 2 + 1 + b)).locus 𝔶 S = (tied D b).locus 𝔶 S ∧
    (tied₀ D (n / 2 + 1 + b) j).locus 𝔶 S = (tied₀ D b j).locus 𝔶 S := by
  have this (Z) := (FlaggedLoci.tied_le (O := O) o h Z (.inr ⟨rfl, rfl⟩) (uS O D.K n).toLoc).antisymm (FlaggedLoci.tied_le o h Z (.inl ⟨rfl, rfl⟩) _)
  rw [zero_add] at this
  exact ⟨locus_congr (this ∅), locus_congr (this {j})⟩

namespace IsUnobstructed₃
variable (U : IsUnobstructed₃ 𝔶 S)
include U
theorem at_of_std (h : 𝔠.Std n b) : 𝔠.At 𝔶 := ⟨h.valid, h.le_core.trans U.ge⟩
theorem smooth_loc (q : 𝔭.IsPrime) (l : 𝔠.all O n S ≤ 𝔭) (l' : 𝔭 ≤ 𝔶) : SmoothAt (toLoc O D.K n) (𝔠.loc O n) (𝔠.all O n S) 𝔭 := by
  rw [Cond.all, ← FlaggedLoci.map_ideal] at l ⊢
  exact (U.smooth.mono q (le_sup_left.trans l) l').sup (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans l))
theorem regAt_core : RegAt (core O n D S) 𝔶 := by
  have l : (FlaggedLoci.𝔡 D.K).all O n S ⊔ FlaggedLoci.triv (DistinguishedWildPrimes D) (uS O D.K n).toPar ≤ 𝔶 := U.ge
  rw [← FlaggedLoci.map_triv, sup_le_iff, Ideal.map_le_iff_le_comap] at l
  have := ((U.smooth_loc U.smooth.prime l.1 le_rfl).sup l.2).regAt' (FlaggedLoci.reg_core _ D.f1)
  rwa [FlaggedLoci.map_triv] at this

variable (h : 𝔠.At 𝔶)
include h
theorem diag_le : 𝔠.diag.all O n S ≤ 𝔶 := by
  refine sup_le U.smooth.mem (FlaggedLoci.diag_ideal.trans_le (sup_le h.le (Ideal.span_le.2 ?_)))
  rintro _ ⟨v, g, i, k, e, rfl⟩
  exact U.ge (FlaggedLoci.mem_core (.cut v g i k (FlaggedLoci.across_univ (Fin.val_ne_of_ne e))))
theorem regAt_diag : RegAt (𝔠.diag.all O n S) 𝔶 := by
  have q := U.smooth.prime
  have s := U.smooth_loc q (U.diag_le h) le_rfl
  have := s.comp ((h.toValid.smooth_diag (O := O) D.f1).mono inferInstance (s.le.trans (Ideal.comap_mono s.mem)) (le_maximalIdeal Ideal.IsPrime.ne_top'))
  rw [Algebra.comp_ofId] at this
  exact this.regAt FlaggedLoci.reg_coef
theorem comap_diag : (sat (𝔠.diag.all O n S) 𝔶).comap (toLoc O D.K n) = 𝔠.diag.loc O n := by
  have q := U.smooth.prime
  have s := U.smooth_loc q (U.diag_le h) le_rfl
  exact s.comap_sat.trans ((sat_le (h.toValid.prime_diag D.f1) le_rfl (s.le.trans (Ideal.comap_mono s.mem))).antisymm (le_sat inferInstance))
theorem nice_diag : Nice (𝔠.all O n S) (sat (𝔠.diag.all O n S) 𝔶) 𝔶 :=
  ⟨(U.regAt_diag h).isPrime_sat, FlaggedLoci.all_le.trans (le_sat U.smooth.prime), sat_le U.smooth.prime (U.diag_le h) le_rfl,
    FlaggedLoci.avoids_comap.1 (by rw [U.comap_diag h]; exact h.toValid.avoids D.f1)⟩
theorem smoothAt (N : Nice (𝔠.all O n S) 𝔭 𝔶) : SmoothAt (Algebra.ofId O _) (𝔠.coef O) (𝔠.all O n S) 𝔭 := by
  have q := N.prime
  have s := U.smooth_loc q N.ge N.le
  have := s.comp (h.toValid.smooth D.f1 inferInstance (s.le.trans (Ideal.comap_mono s.mem)) (FlaggedLoci.avoids_comap.2 N.avoids))
  rwa [Algebra.comp_ofId] at this
theorem regAt_all (N : Nice (𝔠.all O n S) 𝔭 𝔶) : RegAt (𝔠.all O n S) 𝔭 := (U.smoothAt h N).regAt FlaggedLoci.reg_coef
theorem locus_le_diag : 𝔠.locus 𝔶 S ≤ sat (𝔠.diag.all O n S) 𝔶 := sat_le (U.nice_diag h).prime (U.nice_diag h).ge le_rfl
theorem nice : Nice (𝔠.all O n S) (𝔠.locus 𝔶 S) 𝔶 :=
  have N := U.nice_diag h
  ⟨(U.regAt_all h N).isPrime_sat, le_sat N.prime, (U.locus_le_diag h).trans N.le,
    fun v _ _ e => (N.avoids v e).imp fun _ => mt (U.locus_le_diag h ·)⟩
theorem nice_all (N : Nice (𝔠.locus 𝔶 S) 𝔭 𝔶) : Nice (𝔠.all O n S) 𝔭 𝔶 := { N with ge := (U.nice h).ge.trans N.ge }
theorem isCompleteNoetherianLocal_locus : IsCNL (𝒰 O D.K n ⧸ 𝔠.locus 𝔶 S) :=
  have := FlaggedLoci.noeth (le_sup_left.trans (U.nice h).ge) inferInstance
  Ser.isCompleteNoetherianLocal_series_quotient (U.nice h).prime.ne_top
theorem sat_eq (N : Nice (𝔠.locus 𝔶 S) 𝔭 𝔶) : sat (𝔠.all O n S) 𝔭 = 𝔠.locus 𝔶 S :=
  have M := U.nice h
  ((U.regAt_all h (U.nice_all h N)).sat_eq M.prime M.ge N.ge).symm.trans ((U.regAt_all h (U.nice_diag h)).sat_eq M.prime M.ge (U.locus_le_diag h))
theorem regAt (N : Nice (𝔠.locus 𝔶 S) 𝔭 𝔶) : RegAt (𝔠.locus 𝔶 S) 𝔭 :=
  (U.regAt_all h (U.nice_all h N)).congr ((U.nice h).ge.trans (le_sat N.prime)) (U.sat_eq h N).ge
theorem comap_locus : (𝔠.locus 𝔶 S).comap (toLoc O D.K n) = sat (𝔠.loc O n) (𝔠.diag.loc O n) := by
  have N := U.nice_diag h
  rw [← U.comap_diag h]; exact (U.smooth_loc N.prime N.ge N.le).comap_sat
theorem t_mem (j : Fin n) : (uS O D.K n).t j ∈ 𝔠.locus 𝔶 S ↔ j.1 ∈ 𝔠.zero := by
  refine ⟨fun m => ?_, fun m => (U.nice h).ge (Ideal.mem_sup_right (Cond.Eqn.zero j m).mem)⟩
  rw [← h.toValid.t_mem (O := O) D.f1, ← U.comap_diag h, Ideal.mem_comap, FlaggedLoci.toLoc_t]
  exact U.locus_le_diag h m
theorem p_mem : (p : 𝒰 O D.K n) ∈ 𝔠.locus 𝔶 S ↔ 𝔠.modp := by
  rw [← map_natCast (algebraMap O _)]
  refine ⟨fun m => by_contra fun e => ?_, fun m => (U.nice h).ge (Ideal.mem_sup_right (Cond.Eqn.modp _ m (IsScal.p_mem (O := O))).mem)⟩
  have q := (U.nice_diag h).prime
  obtain ⟨u, a, c⟩ := (mem_sat inferInstance).1 ((U.smoothAt h (U.nice_diag h)).comap_sat.le m)
  rw [FlaggedLoci.coef_neg e, Ideal.mem_bot, mul_eq_zero, Nat.cast_eq_zero] at c
  exact a (c.resolve_right (NeZero.ne p) ▸ zero_mem _)
theorem lift_tan (N : Nice (𝔠.locus 𝔶 S) 𝔭 𝔶) : ∃ u ∉ 𝔭, ∀ {B : Type} [CommRing B] [Algebra O B] [IsCNL B] (f : 𝒰 O D.K n →ₐ[O] B)
    [IsLocalHom f], 𝔠.locus 𝔶 S ≤ RingHom.ker f → ∀ d ∈ Tan (f.comp (toLoc O D.K n)) (𝔠.loc O n), ∃ d' ∈ Tan f (𝔠.locus 𝔶 S),
      ∀ a, d' (toLoc O D.K n a) = f u * d a := by
  obtain ⟨u, hu, H⟩ := (U.smooth_loc N.prime (U.nice_all h N).ge N.le).exists_tan
  obtain ⟨s, hs, K⟩ := FlaggedLoci.exists_denom (I := 𝔠.all O n S) N.prime (FlaggedLoci.noeth le_sup_left inferInstance)
  refine ⟨s * u, N.prime.mul_notMem hs hu, fun f _ l d hd => ?_⟩
  obtain ⟨d', m, e⟩ := H f ((U.nice h).ge.trans l) d hd
  refine ⟨f s • d', ⟨(Submodule.smul_mem _ (f s) m).1, fun r hr => ?_⟩, fun a => by simp [e, mul_assoc]⟩
  have := m.2 _ (K r ((U.sat_eq h N).ge hr))
  rwa [m.1, show f r = 0 from l hr, zero_mul, add_zero] at this
theorem loc_le : 𝔠.loc O n ≤ (𝔠.locus 𝔶 S).comap (toLoc O D.K n) := (le_sat (h.toValid.prime_diag D.f1)).trans (U.comap_locus h).ge
theorem exists_tan (N : Nice (𝔠.locus 𝔶 S) 𝔭 𝔶) : ∃ u ∉ 𝔭, ∀ {B : Type} [CommRing B] [Algebra O B] [IsCNL B] (f : 𝒰 O D.K n →ₐ[O] B)
    [IsLocalHom f], 𝔠.locus 𝔶 S ≤ RingHom.ker f → ∀ dt ψ, 𝔠.Allows dt ψ → ∃ d ∈ Tan f (𝔠.locus 𝔶 S),
      (∀ j, d ((uS O D.K n).t j) = f u * dt j) ∧ ∀ v g i, d ((uS O D.K n).δ v g i) = f u * ψ v g i * f ((uS O D.K n).δ v g i) := by
  have q := N.prime
  obtain ⟨u, hu, H⟩ := U.lift_tan h N
  obtain ⟨s, hs, K⟩ := h.toValid.exists_tan D.f1 inferInstance ((U.loc_le h).trans (Ideal.comap_mono N.ge)) (FlaggedLoci.avoids_comap.2 N.avoids)
  refine ⟨u * toLoc O D.K n s, q.mul_notMem hu hs, fun f _ l dt ψ al => ?_⟩
  have : IsLocalHom (f.comp (toLoc O D.K n)) := ⟨fun _ x => .of_map (toLoc O D.K n) _ (.of_map f _ x)⟩
  obtain ⟨d, hd, a, c⟩ := K (f.comp (toLoc O D.K n)) (fun r m => l (U.loc_le h m)) dt ψ al
  obtain ⟨d', m, e⟩ := H f l d hd
  refine ⟨d', m, ?_⟩
  simp only [← FlaggedLoci.toLoc_t, ← FlaggedLoci.toLoc_δ, e, a, c, map_mul, mul_assoc, AlgHom.comp_apply, implies_true, and_self]
theorem exists_derivation_fixing_entries (N : Nice (𝔠.locus 𝔶 S) 𝔭 𝔶) {j : Fin n} (hj : j.1 ∉ 𝔠.zero) : ∃ u ∉ 𝔭, ∃ d ∈ Tan (mkₐ O (𝔠.locus 𝔶 S)) (𝔠.locus 𝔶 S),
    d ((uS O D.K n).t j) = mkₐ O _ u ∧ ∀ v g i k, d (((uS O D.K n).c v g).y i k) = 0 := by
  have q := N.prime
  have := U.isCompleteNoetherianLocal_locus h
  have loc := FlaggedLoci.local_mk (O := O) (𝔠.locus 𝔶 S)
  have l : 𝔠.locus 𝔶 S ≤ RingHom.ker (mkₐ O (𝔠.locus 𝔶 S)) := fun _ => eq_zero_iff_mem.2
  generalize mkₐ O (𝔠.locus 𝔶 S) = f at loc l ⊢
  have : IsLocalHom (f.comp (toLoc O D.K n)) := ⟨fun _ x => .of_map (toLoc O D.K n) _ (.of_map f _ x)⟩
  have l' : 𝔠.loc O n ≤ RingHom.ker (f.comp (toLoc O D.K n)) := fun r m => l (U.loc_le h m)
  obtain ⟨u, hu, H⟩ := U.lift_tan h N
  obtain ⟨s, hs, K⟩ := h.toValid.exists_tan D.f1 inferInstance ((U.loc_le h).trans (Ideal.comap_mono N.ge)) (FlaggedLoci.avoids_comap.2 N.avoids)
  obtain ⟨d, hd, a, c⟩ := K _ l' (Pi.single j 1) 0 ⟨fun i m => Pi.single_eq_of_ne (by rintro rfl; exact hj m) _, by simp, fun _ _ => .const 0, by simp, by simp, by simp⟩
  obtain ⟨d₁, hd₁, a₁, c₁⟩ := FlaggedLoci.exists_tan_y l' hd (by simp [c]) 0 (by simp) (fun _ _ _ => .const 0) (by simp)
  obtain ⟨d', m, e⟩ := H f l d₁ hd₁
  refine ⟨u * toLoc O D.K n s, q.mul_notMem hu hs, d', m, ?_, fun v g i k => ?_⟩
  · rw [← FlaggedLoci.toLoc_t, e, a₁, a]; simp
  · rw [← FlaggedLoci.toLoc_y, e, c₁]; simp
theorem spansAt (s : 𝔠.Std n b) {v} (c : 𝔠.cut v = ∅) (t : v ∉ 𝔠.tie) :
    SpansAt (fun g => ((uS O D.K n).c v g).y) (Gal.tri n _ (up v.1)) (𝔠.locus 𝔶 S) := by
  have q := (U.nice h).prime
  have := U.isCompleteNoetherianLocal_locus h
  have : IsLocalHom ((mkₐ O (𝔠.locus 𝔶 S)).comp (toLoc O D.K n)) := ⟨fun _ x => .of_map (toLoc O D.K n) _ ((FlaggedLoci.local_mk (O := O) (𝔠.locus 𝔶 S)).1 _ x)⟩
  have l : 𝔠.loc O n ≤ RingHom.ker ((mkₐ O (𝔠.locus 𝔶 S)).comp (toLoc O D.K n)) := fun r m => eq_zero_iff_mem.2 (U.loc_le h m)
  let ι := algebraMap (𝒰 O D.K n ⧸ 𝔠.locus 𝔶 S) (𝔠.locus 𝔶 S).ResidueField
  let ρ : Dec v.1 →* Mat n _ := ι.mapMatrix.toMonoidHom.comp
    ⟨⟨fun g => ((uL O D.K n).c v g).y.map ((mkₐ O (𝔠.locus 𝔶 S)).comp (toLoc O D.K n)), FlaggedLoci.y_one l v⟩, FlaggedLoci.y_mul l v⟩
  have e (g) : ((uS O D.K n).c v g).y.map (algebraMap _ (𝔠.locus 𝔶 S).ResidueField) = ρ g := by
    ext i k; rw [Matrix.map_apply, ← FlaggedLoci.toLoc_y]; rfl
  apply FlaggedLoci.spansAt_of_field
  simp only [e]
  refine FlaggedLoci.span_field ρ (fun g i k o => (congrArg ι (FlaggedLoci.y_tri l v g i k o)).trans ι.map_zero) (fun i => ι.toMonoidHom.comp (FlaggedLoci.chr l v i))
    (fun g i => congrArg ι (FlaggedLoci.y_diag l v g i)) fun i k o => ?_
  obtain ⟨g, g', x⟩ := FlaggedLoci.exists_commutatorEntry_notMem_sat (O := O) s.valid D.f1 (fun w => lt_of_lt_of_le (by positivity) (D.le_locDeg D.L_le_K D.K_le_F w.2)) c t o
  rw [← U.comap_locus h, Ideal.mem_comap, ← Ideal.algebraMap_residueField_eq_zero] at x
  exact ⟨g, g', by simpa only [← e, FlaggedLoci.commutatorEntry, map_sub, map_mul, FlaggedLoci.toLoc_y, Matrix.map_apply] using x⟩
theorem locus_eq (U' : IsUnobstructed₃ 𝔶' S) (q : 𝔭.IsPrime) (l : 𝔠.diag.all O n S ≤ 𝔭) (l' : 𝔭 ≤ 𝔶 ⊓ 𝔶') : 𝔠.locus 𝔶 S = 𝔠.locus 𝔶' S := by
  obtain ⟨a, c⟩ := le_inf_iff.1 l'
  rw [Cond.locus, ← (U.regAt_diag h).sat_eq q l a, (U'.regAt_diag ⟨h.toValid, le_sup_right.trans (FlaggedLoci.all_le.trans (l.trans c))⟩).sat_eq q l c, Cond.locus]
end IsUnobstructed₃

theorem locus_mono (h : 𝔠.ideal O (uS O D.K n).toLoc ≤ 𝔠'.ideal O (uS O D.K n).toLoc) (l : S ≤ T) (U : IsUnobstructed₃ 𝔶 S) (U' : IsUnobstructed₃ 𝔶 T)
    (v : 𝔠.Valid n) (a : 𝔠'.At 𝔶) : 𝔠.locus 𝔶 T ≤ 𝔠'.locus 𝔶 S := by
  have c : 𝔠.At 𝔶 := ⟨v, h.trans a.le⟩
  refine (U'.sat_eq c { U.nice_diag a with ge := (U'.locus_le_diag c).trans (sat_mono (sup_le_sup (sols_anti l) ?_) le_rfl) }).ge.trans
    (sat_mono (sup_le_sup (sols_anti l) h) le_rfl)
  rw [FlaggedLoci.diag_ideal, FlaggedLoci.diag_ideal]; exact sup_le_sup_right h _

end ArtinAllFields.EF.RankInduction₂
