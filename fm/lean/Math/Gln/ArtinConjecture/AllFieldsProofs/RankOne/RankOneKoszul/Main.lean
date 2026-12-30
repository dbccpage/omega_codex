import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.CapCommutation
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.RankOneKoszul.TwistedKoszulCochains
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.RankOneKoszul.SUnitCoordinates
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.RankOneKoszul.BocksteinCup
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.RankOneKoszulBockstein
open ArtinAllFields ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Zeta
open scoped ArtinAllFields.Zeta.RankOneChains.RankOneCoordinates

theorem sign_step {R : Type} [CommRing R] (C g l : ℕ) : (-1 : R) ^ C * (-1) ^ g = (-1) ^ l * (-1) ^ ((g + l) + C) := by
  have h : ((-1 : R) ^ l) * ((-1 : R) ^ l) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [pow_add, pow_add]
  linear_combination (-((-1 : R) ^ C * (-1) ^ g)) * h

variable {p q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  [NeZero q] {X : Side p K} {S : Set (Pl K)} {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K}

theorem kos_main [IsLocalRing R] (ba : IsBasis S u 0 τ ψ) {χ : (Af K)ˣ →* Rˣ} (ok : IsChar p S fun _ : Fin 1 => χ) (ord : ∃ e, χ ^ p ^ e = 1) (root : χ (part S (princ (u 0))) = 1)
    (φ : R →+* R') (su : Function.Surjective φ) (ch : (p : R') = 0) (one : ∀ a, φ (χ (part S a)) = 1) :
    ∃ k : Finset (Fin r) → (X.one S χ).Ch →ₗ[R] R, (∀ J (i : ℤ), i ≠ J.card → ∀ x ∈ DifferentialGrading.X i, k J x = 0) ∧
      (∀ J x, k J (d x) = ∑ a ∈ Jᶜ, (-1) ^ {b ∈ J | b < a}.card * ((χ (part S (princ (u a.succ))) : R) - 1) * k (insert a J) x) ∧
      ∀ cap : Fin r → Module.End R' (X.one S (1 : (Af K)ˣ →* R'ˣ)).Ch, (∀ a, RankOneChains.IsCap X S 1 (τ a.succ) 1 (cap a)) →
        ∀ J, ∃ (c : ℤˣ) (h : (X.one S (1 : (Af K)ˣ →* R'ˣ)).Ch →ₗ[R'] R'), ∀ x,
          φ (k J x) = c • mass R' X S ((J.sort.map cap).prod (RankOneChains.chg X S χ φ 1 x)) + h (d (RankOneChains.chg X S χ φ 1 x)) := by
  obtain rfl := ba.card
  have lev := ok.lev
  obtain ⟨e, he⟩ := ord
  let χt : Kˣ →* Rˣ := χ.comp ((part S).comp princ)
  have hu0 : u 0 ∈ S.unit K := RankOneChains.sUnit_princ.1 (ba.unit 0)
  have τu0 : ((RankOneChains.onK S (τ 0)) (u 0)).toAdd = 1 := by simp [RankOneChains.onK, ba.dual]
  have t0 : ∀ a, RankOneChains.RankOneCoordinates.chars ba a (u 0) = 1 := by
    intro a; simp [RankOneChains.RankOneCoordinates.chars, RankOneChains.onK, ba.dual, Fin.succ_ne_zero]
  have he' : ∀ g, χt g ^ p ^ e = 1 := fun g => by
    show χ (part S (princ g)) ^ p ^ e = 1
    rw [← MonoidHom.pow_apply, he, MonoidHom.one_apply]
  obtain ⟨N, _, hpN, ν, xN, gsum, νadd, hχν, hνt⟩ := exists_nu (R := R) (S.unit K) (RankOneChains.onK S (τ 0)) (u 0) hu0 τu0 ba.root
    (u ∘ (0 : Fin (rk S + 1)).succAbove) (RankOneChains.RankOneCoordinates.chars ba) (RankOneChains.RankOneCoordinates.dual lev ba) t0 χt e he' root ok.nil
  obtain ⟨π, πU, πact⟩ := exists_frame (G := Kˣ) (I := SubspaceFlagVertex K 1) (S.unit K) (fun v => RankOneChains.RankOneCoordinates.fr [v])
    (fun γ v => RankOneChains.RankOneCoordinates.isFrame γ [v] (List.cons_ne_nil _ _))
  let Xs : Fin (rk S) → Rˣ := fun a => χt (u ((0 : Fin (rk S + 1)).succAbove a))
  let nn : Fin (rk S) → SubspaceFlagVertex K 1 → ZMod N := fun a v => ν a (π v)
  have hn : ∀ a (w : S.unit K) v, nn a ((w : Kˣ) • v) = ν a w + nn a v := fun a w v => by
    simp only [nn]; rw [πact w w.2 v, νadd a w w.2 (π v) (πU v)]
  let L : List (Fin (rk S)) := (List.finRange (rk S)).reverse
  have Lsorted : L.Pairwise (· > ·) := List.pairwise_reverse.2 (List.pairwise_lt_finRange _)
  have Lmem : ∀ a, a ∈ L := by simp [L]
  have LtoF : L.toFinset = Finset.univ := by ext; simp [L]
  have filter_len : ∀ J : Finset (Fin (rk S)), (L.filter (· ∈ J)).length = J.card := by
    intro J
    rw [← List.toFinset_card_of_nodup ((List.nodup_reverse.2 (List.nodup_finRange _)).filter _)]
    congr 1; ext a; simp [L]
  let KJ : Finset (Fin (rk S)) → List (SubspaceFlagVertex K 1) → R := fun J => RankOneKoszulBockstein.K (k0 Xs nn) (k1 Xs nn) L J
  have prodL : ∀ (w : S.unit K), (L.map fun a => ((pw (Xs a) (ν a w) : Rˣ) : R)).prod = (χt w : R) := by
    intro w
    rw [hχν w w.2, Units.coe_prod, Fin.prod_univ_def]
    simp [L, List.map_reverse, List.prod_reverse, Xs]
  have twist : ∀ J, ∀ w ∈ S.unit K, ∀ s, KJ J (s.map (w • ·)) * (χ (part S (princ w)) : R) = KJ J s := by
    intro J w hw s
    have := K_map (k0 Xs nn) (k1 Xs nn) (fun (w : S.unit K) v => (w : Kˣ) • v) (fun a (w : S.unit K) => ((pw (Xs a) (ν a w) : Rˣ) : R))
      (fun a w v => k0_act Xs nn xN _ (fun a (w : S.unit K) => ν a w) hn a w v)
      (fun a w v v' => k1_act Xs nn xN _ (fun a (w : S.unit K) => ν a w) hn a w v v') ⟨w, hw⟩ L J s
    rw [prodL] at this
    exact this
  choose E hE using fun J => exists_ev X ok lev (KJ J) (K_nil_eq _ _ L J) (twist J)
  let εJ : Finset (Fin (rk S)) → R := fun J => (-1 : R) ^ (J.card.choose 2)
  refine ⟨fun J => εJ J • E J, ?_, ?_, ?_⟩
  · intro J i hi x hx
    have fl : ∀ s : List (SubspaceFlagVertex K 1), s.length ≠ J.card + 1 → KJ J s = 0 := fun s hs => K_len _ _ L J s (by rwa [filter_len J])
    simp only [LinearMap.smul_apply, ev_deg X ok (hE J) J.card fl i hi x hx, smul_zero]
  · intro J x
    let coef : Fin (rk S) → R := fun a => (-1 : R) ^ (J.filter (· < a)).card * ((χ (part S (princ (u a.succ))) : R) - 1)
    let f : (X.one S χ).Ch →+ R := (εJ J • E J).toAddMonoidHom.comp (DifferentialGrading.d (M := (X.one S χ).Ch))
    let g : (X.one S χ).Ch →+ R := ∑ a ∈ Jᶜ, coef a • (εJ (insert a J) • E (insert a J)).toAddMonoidHom
    have key : ∀ y, f y = g y := by
      refine RankOneChains.gen_ind X ok (P := fun y => f y = g y) (fun b c s => ?_) (fun y y' hy hy' => by rw [map_add, map_add, hy, hy'])
      have hg : ∀ J' t, E J' (RankOneChains.gen X S χ c.out t) = KJ J' t := fun J' t => by simpa using hE J' c t 1
      have lhs : f (b • RankOneChains.gen X S χ c.out s) = εJ J * (b * RankOneChains.Wang.δ (KJ J) s) := by
        simp only [f, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Sys.d_smul, RankOneChains.d_gen X ok, LinearMap.smul_apply, map_smul,
          smul_eq_mul]
        rw [RankOneChains.Wang.map_cob (E J), δ_def]
        simp only [hg]; ring
      have rhs : g (b • RankOneChains.gen X S χ c.out s) = ∑ a ∈ Jᶜ, coef a * (εJ (insert a J) * (b * KJ (insert a J) s)) := by
        simp only [g, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply, hE, smul_eq_mul]
      rw [lhs, rhs]
      have dK := δ_K (k0 Xs nn) (k1 Xs nn) (fun a => (Xs a : R)) (k0_d Xs nn xN) (k1_cocycle Xs nn xN gsum) L Lsorted J s
      simp only [KJ] at dK ⊢
      rw [dK, LtoF, ← Finset.compl_eq_univ_sdiff, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have haJ : a ∉ J := Finset.mem_compl.1 ha
      have e1 : J.filter (fun c => c ∈ L ∧ a < c) = J.filter (fun c => a < c) := Finset.filter_congr fun c _ => by simp [Lmem]
      have e2 : J.card = (J.filter (fun c => a < c)).card + (J.filter (· < a)).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun c _ h1 h2 => lt_asymm h1 h2)]
        congr 1; ext c; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hc; rcases lt_trichotomy a c with h | h | h
          · exact Or.inl ⟨hc, h⟩
          · exact absurd (h ▸ hc) haJ
          · exact Or.inr ⟨hc, h⟩
        · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
      have e3 : (insert a J).card.choose 2 = ((J.filter (fun c => a < c)).card + (J.filter (· < a)).card) + J.card.choose 2 := by
        rw [Finset.card_insert_of_notMem haJ, Nat.choose_succ_succ, Nat.choose_one_right, ← e2]
      have xs : ((Xs a : Rˣ) : R) = (χ (part S (princ (u a.succ))) : R) := by simp [Xs, χt, Fin.succAbove_zero]
      simp only [coef, εJ, e1, e3, xs]
      linear_combination (b * (((χ (part S (princ (u a.succ))) : R) - 1) * RankOneKoszulBockstein.K (k0 Xs nn) (k1 Xs nn) L (insert a J) s)) *
        sign_step (R := R) (J.card.choose 2) (J.filter (fun c => a < c)).card (J.filter (· < a)).card
    have := key x
    simpa [f, g, coef, AddMonoidHom.finsetSum_apply, mul_assoc] using this
  · intro cap hcap J
    obtain ⟨_⟩ := RankOneChains.RankOneCoordinates.nonempty_algebra (R := R') ch
    have ok1 : RankOneChains.Ok p S (1 : (Af K)ˣ →* R'ˣ) := RankOneChains.RankOneCoordinates.admissible_trivialCharacter (p := p) R' lev
    have cy : IsCyc R' q := ⟨p, Fact.out, ch, ba.pow⟩
    let ρ : ZMod q →+ R' := (algebraMap (ZMod p) R').toAddMonoidHom.comp (RankOneChains.RankOneCoordinates.reductionModP₂ ba).toAddMonoidHom
    have ρ1 : ρ 1 = 1 := by simp [ρ]
    let Fa : Fin (rk S) → SubspaceFlagVertex K 1 → R' := fun a v => algebraMap (ZMod p) R' ((RankOneChains.RankOneCoordinates.chars ba a (π v)).toAdd)
    have hFa : ∀ a, ∀ w ∈ S.unit K, ∀ v, Fa a (w • v) = Fa a v + ρ (τ a.succ (part S (princ w))).toAdd := by
      intro a w hw v
      simp only [Fa, πact w hw v, map_mul, toAdd_mul, map_add]
      rw [add_comm]
      simp [ρ, RankOneChains.RankOneCoordinates.chars, RankOneChains.onK]
    let K0 : List (Fin (rk S)) → List (SubspaceFlagVertex K 1) → R' := fun L' => RankOneKoszulBockstein.K (fun _ _ => (1 : R')) (fun a v w => Fa a v - Fa a w) L' J
    have hX1 : ∀ a, φ ((Xs a : Rˣ) : R) = 1 := fun a => one _
    have cast_val : ∀ k : ZMod N, ((k.val : ℕ) : R') = algebraMap (ZMod p) R' (ZMod.castHom hpN (ZMod p) k) := fun k => by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, map_natCast]
    have φk0 : ∀ a v, φ (k0 Xs nn a v) = 1 := fun a v => by
      simp only [k0, pw, Units.val_pow_eq_pow_val, map_pow, hX1, one_pow]
    have φk1 : ∀ a v w, φ (k1 Xs nn a v w) = Fa a v - Fa a w := fun a v w => by
      simp only [k1, pw, gs, Units.val_pow_eq_pow_val, map_pow, map_mul, map_sum, hX1, one_pow, one_mul, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
      rw [cast_val, map_sub, map_sub, hνt a _ (πU v), hνt a _ (πU w)]
    have φK : ∀ s, φ (KJ J s) = K0 L s := fun s => by
      simp only [KJ, K0]
      rw [K_ringHom]
      congr 1
      · funext a v; exact φk0 a v
      · funext a v w; exact φk1 a v w
    have hnilEqZero : ∀ L', K0 L' [] = 0 := fun L' => K_nil_eq _ _ L' J
    have hunitInvariant : ∀ L', ∀ w ∈ S.unit K, ∀ s, K0 L' (s.map (w • ·)) * ((1 : (Af K)ˣ →* R'ˣ) (part S (princ w)) : R') = K0 L' s := by
      intro L' w hw s
      have := K_map (fun _ _ => (1 : R')) (fun a v w => Fa a v - Fa a w) (fun (w : S.unit K) v => (w : Kˣ) • v) (fun _ _ => (1 : R'))
        (fun _ _ _ => by simp) (fun a w' v v' => by simp only [hFa a w' w'.2, mul_one]; ring) ⟨w, hw⟩ L' J s
      simpa using this
    have K0d : ∀ L', L'.Pairwise (· > ·) → RankOneChains.Wang.δ (K0 L') = 0 := by
      intro L' hL'
      funext s
      rw [δ_K (fun _ _ => (1 : R')) (fun a v w => Fa a v - Fa a w) (fun _ => (1 : R')) (fun _ _ _ => by simp) (fun _ _ _ _ => by ring) L' hL' J s]
      simp
    have mg : ∀ ℓ s, mass R' X S (RankOneChains.gen X S 1 ℓ s) = if s.length = 1 then 1 else 0 := fun ℓ s => by
      rw [← Lat.mass_ind (X := X) (R := R') ℓ s]
      congr 1
    have iter : ∀ (L' : List (Fin (rk S))), L'.Pairwise (· > ·) → ∀ (Ev : (X.one S (1 : (Af K)ˣ →* R'ˣ)).Ch →ₗ[R'] R'),
        (∀ (c : RankOneChains.Pic X S) s (a : R'), Ev (a • RankOneChains.gen X S 1 c.out s) = a * K0 L' s) →
        ∃ (c : ℤˣ) (h : (X.one S (1 : (Af K)ˣ →* R'ˣ)).Ch →ₗ[R'] R'), ∀ y,
          Ev y = c • mass R' X S ((((L'.filter (· ∈ J)).reverse.map cap).prod) y) + h (d y) := by
      intro L'
      induction L' with
      | nil =>
        intro _ Ev hEv
        refine ⟨1, 0, fun y => ?_⟩
        simp only [List.filter_nil, List.reverse_nil, List.map_nil, List.prod_nil, Module.End.one_apply, one_smul, LinearMap.zero_apply, add_zero]
        refine RankOneChains.gen_ind X ok1 (P := fun y => Ev y = mass R' X S y) (fun a c s => ?_) (fun y y' hy hy' => by rw [map_add, map_add, hy, hy']) y
        rw [hEv, map_smul, mg, smul_eq_mul]
        simp [K0, RankOneKoszulBockstein.K]
      | cons a L' ih =>
        intro hs Ev hEv
        obtain ⟨hlt, hs'⟩ := List.pairwise_cons.1 hs
        obtain ⟨Ev', hEv'⟩ := exists_ev X ok1 lev (K0 L') (hnilEqZero L') (hunitInvariant L')
        obtain ⟨c', h', hc'⟩ := ih hs' Ev' hEv'
        by_cases ha : a ∈ J
        · have eK : K0 (a :: L') = cupOneCochain (fun v w => Fa a v - Fa a w) (K0 L') := by simp [K0, RankOneKoszulBockstein.K, ha]
          have hκ := RankOneChains.RankOneCoordinates.isHom_cap X ok1 cy (ba.smooth a.succ) (hcap a)
          obtain ⟨h, hh⟩ := cap_step X lev (ba.smooth a.succ) cy ρ ρ1 (hcap a) (Fa a) (hFa a) (K0 L') (hnilEqZero L')
            (fun w hw s => by simpa using hunitInvariant L' w hw s) (K0d L' hs') ((L'.filter (· ∈ J)).length)
            (fun s hs => K_len _ _ L' J s hs) Ev' (-Ev) hEv' (fun c s b => by
              rw [LinearMap.neg_apply, hEv, eK]
              have : (fun v w => Fa a w - Fa a v) = fun v w => (-1 : R') * (Fa a v - Fa a w) := by funext v w; ring
              rw [this, cupOneCochain_mul_left]; ring)
          refine ⟨-((-1) ^ (L'.filter (· ∈ J)).length * c'), -(((-1 : R') ^ (L'.filter (· ∈ J)).length) • (h' ∘ₗ cap a)) - h, fun y => ?_⟩
          have e1 := hh y
          rw [LinearMap.neg_apply, hc', hκ.comm] at e1
          have ew : (((a :: L').filter (· ∈ J)).reverse.map cap).prod y = (((L'.filter (· ∈ J)).reverse.map cap).prod) (cap a y) := by
            simp [List.filter_cons, ha, List.map_append, List.prod_append, Module.End.mul_apply]
          rw [ew]
          simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply, Units.smul_def, zsmul_eq_mul,
            Units.val_neg, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, smul_eq_mul] at e1 ⊢
          push_cast
          linear_combination -e1
        · have eK : K0 (a :: L') = K0 L' := by
            funext s
            simp only [K0, RankOneKoszulBockstein.K, ha, if_false]
            cases s with
            | nil => simp [cupZeroCochain₂, K_nil_eq]
            | cons v s => simp [cupZeroCochain₂]
          obtain ⟨c, h, hc⟩ := ih hs' Ev (fun c s b => by rw [hEv, eK])
          refine ⟨c, h, fun y => ?_⟩
          rw [hc y]
          simp [List.filter_cons, ha]
    obtain ⟨G, hG⟩ := exists_ev X ok1 lev (K0 L) (hnilEqZero L) (hunitInvariant L)
    obtain ⟨c, h, hc⟩ := iter L Lsorted G hG
    have sortEq : J.sort = (List.finRange (rk S)).filter (· ∈ J) := by
      apply List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd h1 (lt_asymm h2)) (Finset.sortedLT_sort J).pairwise
        ((List.pairwise_lt_finRange _).filter _)
      apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup J _) ((List.nodup_finRange _).filter _)
      ext a; simp
    have hW : (L.filter (· ∈ J)).reverse = J.sort := by rw [sortEq, List.filter_reverse, List.reverse_reverse]
    have hφ : ∀ x, φ (E J x) = G (RankOneChains.chg X S χ φ 1 x) := by
      intro x
      refine RankOneChains.gen_ind X ok (P := fun x => φ (E J x) = G (RankOneChains.chg X S χ φ 1 x)) (fun b c s => ?_) (fun y y' hy hy' => by rw [map_add, map_add, map_add, map_add, hy, hy']) x
      rw [hE, LinearMap.map_smulₛₗ, RankOneChains.chg_gen X ok (χ' := 1) (fun y => by simpa using one y), hG, map_mul, φK]
    refine ⟨(-1) ^ (J.card.choose 2) * c, φ (εJ J) • h, fun x => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, map_mul, hφ, hc, hW]
    simp only [εJ, map_pow, map_neg, map_one, Units.smul_def, zsmul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, LinearMap.smul_apply, smul_eq_mul]
    push_cast
    ring

end ArtinAllFieldsProofs.RankOneKoszulBockstein
