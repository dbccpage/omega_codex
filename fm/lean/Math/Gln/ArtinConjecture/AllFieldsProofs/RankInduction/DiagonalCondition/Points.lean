import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.DiagonalCondition.FormalGroupCharacters
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DecompositionCharFormalGroup
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ IsLocalRing Filter
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ} {𝔠 : Cond F}

def rep (𝔠 : Cond F) (v : WildPrime F) (i : Fin (n + 1)) : Fin (n + 1) :=
  if v ∈ 𝔠.tie ∧ n / 2 < i.1 then ⟨i.1 - (n / 2 + 1), by omega⟩ else i

def representativeWeight (𝔠 : Cond F) (n : ℕ) (v : WildPrime F) (r : ℕ) : Option ℤ :=
  (𝔠.wt v r).orElse fun _ => if v ∈ 𝔠.tie then 𝔠.wt v (n / 2 + 1 + r) else none

theorem rep_rep (v : WildPrime F) (i : Fin (n + 1)) : rep 𝔠 v (rep 𝔠 v i) = rep 𝔠 v i := by
  unfold rep; split_ifs with a b
  · have := i.2; have := b.2; simp only at this; omega
  · rfl
  · rfl

theorem rep_sh (hn : Odd n) {v : WildPrime F} (ht : v ∈ 𝔠.tie) (i : Fin (n / 2 + 1)) :
    rep 𝔠 v (sh (n / 2 + 1) i : Fin (n + 1)) = rep 𝔠 v (sh 0 i) ∧ rep 𝔠 v (sh 0 i : Fin (n + 1)) = sh 0 i := by
  obtain ⟨m, rfl⟩ := hn
  have := i.2
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩
  · simp only [rep, sh, ht, true_and, apply_ite Fin.val, Fin.val_ofNat, Nat.mod_eq_of_lt (show (2 * m + 1) / 2 + 1 + i.1 < 2 * m + 1 + 1 by omega),
      Nat.mod_eq_of_lt (show 0 + i.1 < 2 * m + 1 + 1 by omega)]
    split_ifs <;> omega
  · simp only [rep, sh, ht, true_and, apply_ite Fin.val, Fin.val_ofNat, Nat.mod_eq_of_lt (show 0 + i.1 < 2 * m + 1 + 1 by omega)]
    split_ifs <;> omega

theorem sh_inj (hn : Odd n) (c : ℕ) (hc : c ≤ n / 2 + 1) {i k : Fin (n / 2 + 1)} (h : (sh c i : Fin (n + 1)) = sh c k) : i = k := by
  obtain ⟨m, rfl⟩ := hn
  have := i.2; have := k.2
  have e := congrArg Fin.val h
  simp only [sh, Fin.val_ofNat, Nat.mod_eq_of_lt (show c + i.1 < 2 * m + 1 + 1 by omega), Nat.mod_eq_of_lt (show c + k.1 < 2 * m + 1 + 1 by omega)] at e
  exact Fin.ext (by omega)

theorem wgt_rep_eq_some (hV : 𝔠.Valid n) {v : WildPrime F} {i : Fin (n + 1)} {h : ℤ} (e : 𝔠.wt v i = some h) : representativeWeight 𝔠 n v (rep 𝔠 v i) = some h := by
  by_cases c : v ∈ 𝔠.tie ∧ n / 2 < i.1
  · obtain ⟨⟨m, hm⟩, -, one⟩ := hV.tie v c.1
    have := i.2
    have q : n / 2 + 1 + (i.1 - (n / 2 + 1)) = i.1 := by omega
    rcases one (i.1 - (n / 2 + 1)) (by omega) with z | z
    · simp [rep, c, representativeWeight, z, q, e]
    · rw [q, e] at z; cases z
  · simp [rep, c, representativeWeight, e]

theorem exists_rep_eq_of_wgt_eq_some {v : WildPrime F} {r : Fin (n + 1)} (hV : 𝔠.Valid n) (hr : rep 𝔠 v r = r) {h : ℤ} (e : representativeWeight 𝔠 n v r = some h) :
    ∃ i : Fin (n + 1), rep 𝔠 v i = r ∧ 𝔠.wt v i = some h := by
  cases c : 𝔠.wt v r with
  | some h' => exact ⟨r, hr, c.trans (by simpa [representativeWeight, c] using e)⟩
  | none =>
    simp only [representativeWeight, c, Option.orElse_none] at e
    split_ifs at e with t
    obtain ⟨⟨m, hm⟩, -, -⟩ := hV.tie v t
    have l : r.1 ≤ n / 2 := by
      by_contra l
      have := congrArg Fin.val hr
      simp only [rep, t, true_and, show n / 2 < r.1 by omega, if_true] at this
      omega
    refine ⟨⟨n / 2 + 1 + r.1, by omega⟩, Fin.ext ?_, e⟩
    simp only [rep, t, true_and, show n / 2 < n / 2 + 1 + r.1 by omega, if_true]
    omega

theorem across_univ {i k : ℕ} : Across .univ i k ↔ i ≠ k := by
  refine ⟨?_, fun ne => (Nat.lt_or_gt_of_ne ne).elim (fun l => ⟨i, trivial, by simp [l]⟩) fun l => ⟨k, trivial, by omega⟩⟩
  rintro ⟨j, -, e⟩ rfl; omega

section ring
variable {B : Type} [CommRing B] [Algebra O B]

theorem epow_zero (g : F.G) : epow O g 0 = (1 : B) := by simp [epow]
theorem epow_mul (g k : F.G) (h : ℤ) : epow O (g * k) h = (epow O g h * epow O k h : B) := by
  simp [epow, mul_zpow]
theorem epow_neg (g : F.G) (h : ℤ) : epow O g h * epow O g (-h) = (1 : B) := by
  simp only [epow, ← map_mul, zpow_neg, Units.mul_inv, map_one]
theorem epow_tors {v : F.Prime} {g : Dec v} (t : ↑g ∈ Tors v) (h : ℤ) : epow O g.1 h = (1 : B) := by
  simp [epow, eps_tors t]

theorem epow_mem [IsLocalRing B] (hp : (p : B) ∈ maximalIdeal B) (g : F.G) (h : ℤ) : epow O g h - (1 : B) ∈ maximalIdeal B := by
  obtain ⟨c, e⟩ := map_dvd ((algebraMap O B).comp (padicIntHom p O)) (F.mu _ (g ^ h).2)
  rw [map_natCast] at e
  rw [show epow O g h = algebraMap O B (padicIntHom p O ((F.ε (g ^ h) : ℤ_[p]ˣ) : ℤ_[p])) by rw [epow, map_zpow]]
  rw [show algebraMap O B (padicIntHom p O ((F.ε (g ^ h) : ℤ_[p]ˣ) : ℤ_[p])) - 1 = p * c from by rw [map_sub, map_one] at e; exact e]
  exact Ideal.mul_mem_right _ _ hp

theorem epow_lc {k : ℕ} (hk : (p : B) ^ k = 0) (h : ℤ) : IsLocallyConstant fun g : F.G => (epow O g h : B) := by
  have c : Continuous fun g : F.G => ((F.ε g ^ h : ℤ_[p]ˣ) : ℤ_[p]) :=
    Units.continuous_val.comp ((continuous_zpow h).comp ((eps p).continuous.comp continuous_subtype_val))
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => (((toZModPow_lc k).comp_continuous c).eventually_eq g).mono fun g' e => ?_
  have : (((F.ε g' ^ h : ℤ_[p]ˣ) : ℤ_[p]) - ((F.ε g ^ h : ℤ_[p]ˣ) : ℤ_[p])) ∈ RingHom.ker (PadicInt.toZModPow (p := p) k) := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]; exact e
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at this
  obtain ⟨d, hd⟩ := this
  have := congrArg ((algebraMap O B).comp (padicIntHom p O)) hd
  rw [map_sub, map_mul, map_pow, map_natCast, hk, zero_mul, sub_eq_zero] at this
  exact this

variable [IsLocalRing B] {k : ℕ} (nil : maximalIdeal B ^ k = ⊥) (hp : (p : B) ∈ maximalIdeal B)
include nil hp

theorem exists_delta (v : WildPrime F) (LB : LocBasis v.1) (W : Option ℤ) (a : Fin (v.1.place.locDeg F.G + 1) → B) (ha : ∀ i, a i ∈ maximalIdeal B) :
    ∃ d : Dec v.1 → B, IsLocallyConstant d ∧ (∀ g h, d (g * h) = d g * d h) ∧ (∀ g : Dec v.1, ↑g ∈ Tors v.1 → d g = 1) ∧
      (∀ g, d g - 1 ∈ maximalIdeal B) ∧ ((∀ i, a i = 0) → ∀ g : Dec v.1, d g = epow O g.1 (W.getD 0)) ∧
      (W = none → ∀ i, d (LB.g i) = 1 + a i) ∧
      ∀ h, W = some h → (∀ g : Dec v.1, g.1.1 ∈ v.1.place.I → d g = epow O g.1 h) ∧
        d ⟨frob v.1, frob_mem v.1⟩ = epow O (frob v.1) h * (1 + a 0) := by
  have pk : (p : B) ^ k = 0 := (Ideal.mem_bot).1 (nil ▸ Ideal.pow_mem_pow hp k)
  cases W with
  | none =>
    obtain ⟨u, lc, mul, m, one, z, val⟩ := exists_fun (-1 : B) nil hp LB.l a ha
    refine ⟨fun g => 1 + u g, lc.comp _, fun g h => by linear_combination mul g h, fun g t => ?_, fun g => by simpa using m g,
      fun e g => by simp [z e, epow_zero], fun _ i => by simp only [val _ i fun j => LB.dual j i], by simp⟩
    simp [one g ((LB.tors g).1 t)]
  | some h =>
    obtain ⟨ν, hI, hF⟩ := exists_unram v.1
    obtain ⟨u, lc, mul, m, one, z, val⟩ := exists_fun (-1 : B) nil hp (fun _ : Unit => ν) (fun _ => a 0) fun _ => ha 0
    refine ⟨fun g => epow O g.1 h * (1 + u g), ((epow_lc pk h).comp_continuous continuous_subtype_val).comp₂ lc fun x y => x * (1 + y),
      fun g g' => by simp only [Subgroup.coe_mul, epow_mul]; linear_combination (epow O g.1 h * epow O g'.1 h) * mul g g',
      fun g t => by simp [epow_tors t, one g fun _ => Pres.hom_tors ν t],
      fun g => ?_, fun e g => by simp [z fun _ => e 0], by simp, ?_⟩
    · have := add_mem (epow_mem (O := O) hp g.1 h) (Ideal.mul_mem_left _ (epow O g.1 h) (m g))
      convert this using 1; ring
    rintro _ ⟨⟩
    refine ⟨fun g hg => by simp [one g fun _ => hI g hg], ?_⟩
    simp [val ⟨frob v.1, frob_mem v.1⟩ () fun _ => by simpa using hF]

end ring

theorem exists_point (hV : 𝔠.Valid n) (LB : ∀ v : WildPrime F, LocBasis v.1) {B : Type} [CommRing B] [Algebra O B] [IsCNL B]
    [IsLocalHom (algebraMap O B)] {k : ℕ} (nil : maximalIdeal B ^ k = ⊥) (hm : ∀ a : O, 𝔠.modp → ¬ IsUnit a → algebraMap O B a = 0)
    (at' : Fin n → B) (ad : ∀ v : WildPrime F, Fin (n + 1) → Fin (v.1.place.locDeg F.G + 1) → B)
    (ae : ∀ v : WildPrime F, Fin n → Fin (v.1.place.locDeg F.G + 1) → B) (mt : ∀ j, at' j ∈ maximalIdeal B) (zt : ∀ j : Fin n, j.1 ∈ 𝔠.zero → at' j = 0)
    (md : ∀ v r l, ad v r l ∈ maximalIdeal B) (me : ∀ v j l, ae v j l ∈ maximalIdeal B) :
    ∃ f : 𝕃 O F n →ₐ[O] B, IsLocalHom f ∧ locs O F n ⊔ 𝔠.diag.ideal O (uL O F n) ≤ RingHom.ker f ∧
      (∀ j, f ((uL O F n).t j) = at' j) ∧
      (∀ v r, rep 𝔠 v r = r → representativeWeight 𝔠 n v r.1 = none → ∀ l, f ((uL O F n).δ v ((LB v).g l) r) = 1 + ad v r l) ∧
      (∀ v r h, rep 𝔠 v r = r → representativeWeight 𝔠 n v r.1 = some h →
        f ((uL O F n).δ v ⟨frob v.1, frob_mem v.1⟩ r) = epow O (frob v.1) h * (1 + ad v r 0)) ∧
      (∀ v r, rep 𝔠 v r = r → (∀ l, ad v r l = 0) → ∀ g, f ((uL O F n).δ v g r) = epow O g.1 ((representativeWeight 𝔠 n v r.1).getD 0)) ∧
      ∀ v j l, f (((uL O F n).c v ((LB v).g l)).e j) = ae v j l := by
  have hp : (p : B) ∈ maximalIdeal B := by
    rw [← map_natCast (algebraMap O B)]; exact map_nonunit _ _ IsScal.p_mem
  have : AnalyticLocalRing O B := AnalyticLocalRing.of_isCNL
  choose d dlc dmul dtors dmem dzero dfree dwt using fun v (r : Fin (n + 1)) => exists_delta (O := O) nil hp v (LB v) (representativeWeight 𝔠 n v r.1) (ad v r) (md v r)
  let δ (v : WildPrime F) (g : Dec v.1) (i : Fin (n + 1)) : B := d v (rep 𝔠 v i) g
  have hd (v r) : rep 𝔠 v r = r → ∀ g, δ v g r = d v r g := fun e g => by simp [δ, e]
  let M (v : WildPrime F) (g : Dec v.1) (j : Fin n) : B := ∏ i : Fin (n + 1) with j.1 < i.1, δ v g i
  have Mmem (v g j) : M v g j - 1 ∈ maximalIdeal B := by
    refine Finset.prod_induction _ (fun x => x - 1 ∈ maximalIdeal B) (fun x y hx hy => ?_) (by simp) fun i _ => dmem v _ g
    convert add_mem (Ideal.mul_mem_left _ x hy) hx using 1; ring
  have Munit (v g j) : IsUnit (M v g j) := by
    by_contra u
    exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem (show M v g j ∈ maximalIdeal B from u) (Mmem v g j)))
  choose U Ulc Umul Umem Uone Uzero Uval using fun v : WildPrime F => fun j : Fin n =>
    exists_fun (at' j) nil hp (LB v).l (fun l => Ring.inverse (M v ((LB v).g l) j) * ae v j l) fun l => Ideal.mul_mem_left _ _ (me v j l)
  let P : Loc F n B := ⟨⟨0, δ⟩, at', fun v g => ⟨Matrix.diagonal (δ v g), fun j => M v g j * U v j g⟩⟩
  have co : ∀ a, P.co a ∈ maximalIdeal B
    | .par .w => zero_mem _
    | .par (.δ v g i) => dmem v _ g
    | .t j => mt j
    | .c v g (.y i k) => by
      show (Matrix.diagonal (δ v g) - 1) i k ∈ _
      rcases eq_or_ne i k with rfl | ne
      · simpa using dmem v _ g
      · simp [ne]
    | .c v g (.e j) => Ideal.mul_mem_left _ _ (Umem v j g)
  have diag (up : Bool) (x : Fin (n + 1) → B) : Matrix.diagonal x ∈ tri n B up := fun i k o => by
    have ne : i ≠ k := fun e => by subst e; cases up <;> simp [Out] at o
    simp [ne]
  have δmul (v g g' i) : δ v (g * g') i = δ v g i * δ v g' i := dmul v _ g g'
  have Mmul (v g g' j) : M v (g * g') j = M v g j * M v g' j := by simp [M, δmul, Finset.prod_mul_distrib]
  have minorP (v g j) : minor at' j (Matrix.diagonal (δ v g)) = M v g j := by simp [minor_tri _ (diag true _), M]
  have δone (v) : ∀ i, δ v 1 i = 1 := fun i => dtors v _ 1 (((LB v).tors 1).2 fun i => map_one _)
  have cd (v i) : IsLocallyConstant fun g => δ v g i := dlc v _
  have cM (v j) : IsLocallyConstant fun g => M v g j := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
    exact (eventually_all.2 fun i => (cd v i).eventually_eq g).mono fun g' e => by simp only [M, e]
  have loc : IsLoc P := by
    refine ⟨fun v i => ⟨fun g g' => δmul v g g' i, isCont_of_lc (cd v i), fun g t => dtors v _ g t⟩, fun v => ⟨?_, fun g g' => ?_, ?_⟩, fun v g t => ?_⟩
    · refine El.ext ?_ (funext fun j => ?_)
      · show Matrix.diagonal (δ v 1) = 1
        rw [show δ v 1 = fun _ => (1 : B) from funext (δone v)]; exact Matrix.diagonal_one
      · show M v 1 j * U v j 1 = 0
        rw [Uone v j 1 fun i => map_one _, mul_zero]
    · refine El.ext ?_ (funext fun j => ?_)
      · show Matrix.diagonal (δ v (g * g')) = triangularAlgebraMul at' (Matrix.diagonal (δ v g)) (Matrix.diagonal (δ v g'))
        rw [triangularAlgebraMul_eq_mul_of_triangular _ (diag true _) (diag true _), Matrix.diagonal_mul_diagonal]
        exact congrArg _ (funext fun i => δmul v g g' i)
      · show M v (g * g') j * U v j (g * g') = defect at' j (Matrix.diagonal (δ v g)) (Matrix.diagonal (δ v g'))
          + minor at' j (Matrix.diagonal (δ v g)) * (M v g' j * U v j g') + M v g j * U v j g * minor at' j (Matrix.diagonal (δ v g'))
          - at' j * (M v g j * U v j g) * (M v g' j * U v j g')
        rw [defect_tri _ (diag true _) (diag true _), minorP, minorP, Mmul, Umul]
        ring
    · rintro (⟨i, k⟩ | j) <;> refine isCont_of_lc ?_
      · show IsLocallyConstant fun g => (Matrix.diagonal (δ v g) - 1 : Mat n B) i k
        rcases eq_or_ne i k with rfl | ne
        · simpa [Function.comp_def] using (cd v i).comp (· - 1)
        · simp [ne]; exact IsLocallyConstant.const (0 : B)
      · exact (cM v j).comp₂ (Ulc v j) (· * ·)
    · have d1 : δ v g = 1 := funext fun i => dtors v _ g t
      have M1 (j) : M v g j = 1 := by simp [M, d1]
      have U1 (j) : U v j g = 0 := Uone v j g (((LB v).tors g).1 t)
      refine ⟨?_, fun j => ?_⟩
      · show (toMat at' (Matrix.diagonal (δ v g))).det = 1
        rw [d1]
        simp
      · show minor at' j (Matrix.diagonal (δ v g)) - at' j * (M v g j * U v j g) = 1
        simp [minorP, M1, U1]
  have hf : (uL O F n).map (P.hom O) = P := Loc.map_hom co
  have fl : IsLocalHom (P.hom O) := (Ser.isLocalHom_iff _).2 fun i => by
    rw [Loc.hom, Ser.ev_X co]; exact co i
  refine ⟨P.hom O, fl, sup_le ((locs_le_ker_iff_isLoc _).2 (hf.symm ▸ loc)) ?_, fun j => ?_, fun v r e w l => ?_, fun v r h e w => ?_, fun v r e z g => ?_, fun v j l => ?_⟩
  · rw [← Ideal.map_eq_bot_iff_le_ker, Cond.map_ideal, hf, Cond.ideal, Ideal.span_eq_bot]
    intro x hx
    induction hx with
    | w => rfl
    | tri v g i k o =>
      show Matrix.diagonal (δ v g) i k = 0
      exact diag _ _ i k o
    | chr v g i => show Matrix.diagonal (δ v g) i i - δ v g i = 0; simp
    | tors v g j t =>
      show M v g j * U v j g = 0
      rw [Uone v j g (((LB v).tors g).1 t), mul_zero]
    | wt v g i h w hI =>
      show d v (rep 𝔠 v i) g - epow O g.1 h = 0
      rw [(dwt v _ h (wgt_rep_eq_some hV w)).1 g hI, sub_self]
    | zero j hj => exact zt j hj
    | cut v g i k a =>
      show Matrix.diagonal (δ v g) i k = 0
      exact Matrix.diagonal_apply_ne _ fun e => across_univ.1 a (congrArg Fin.val e)
    | half v g i k _ a =>
      show Matrix.diagonal (δ v g) i k = 0
      refine Matrix.diagonal_apply_ne _ fun e => ?_
      subst e; obtain ⟨j, -, a⟩ := a; omega
    | tie v g i k t =>
      show Matrix.diagonal (δ v g) (sh 0 i) (sh 0 k) - Matrix.diagonal (δ v g) (sh (n / 2 + 1) i) (sh (n / 2 + 1) k) = 0
      obtain ⟨odd, -, -⟩ := hV.tie v t
      rcases eq_or_ne i k with rfl | ne
      · rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
        simp only [δ]
        rw [(rep_sh (𝔠 := 𝔠) odd t i).1, sub_self]
      · rw [Matrix.diagonal_apply_ne _ fun e => ne (sh_inj odd 0 (Nat.zero_le _) e),
          Matrix.diagonal_apply_ne _ fun e => ne (sh_inj odd _ le_rfl e), sub_zero]
    | modp a m u => exact hm a m u
  · exact congrFun (congrArg Loc.t hf) j
  · rw [show (P.hom O) ((uL O F n).δ v ((LB v).g l) r) = δ v ((LB v).g l) r from congrFun₂ (congrFun (congrArg (fun Q : Loc F n B => Q.δ) hf) v) _ _,
      hd v r e, dfree v r w]
  · rw [show (P.hom O) ((uL O F n).δ v ⟨frob v.1, frob_mem v.1⟩ r) = δ v ⟨frob v.1, frob_mem v.1⟩ r from congrFun₂ (congrFun (congrArg (fun Q : Loc F n B => Q.δ) hf) v) _ _,
      hd v r e, (dwt v r h w).2]
  · rw [show (P.hom O) ((uL O F n).δ v g r) = δ v g r from congrFun₂ (congrFun (congrArg (fun Q : Loc F n B => Q.δ) hf) v) _ _, hd v r e, dzero v r z]
  · rw [show (P.hom O) (((uL O F n).c v ((LB v).g l)).e j) = M v ((LB v).g l) j * U v j ((LB v).g l) from
      congrFun (congrArg El.e (congrFun₂ (congrArg Loc.c hf) v ((LB v).g l))) j,
      Uval v j _ l fun i => (LB v).dual i l, Ring.mul_inverse_cancel_left _ _ (Munit v _ j)]

end ArtinAllFieldsProofs.DecompositionCharFormalGroup
