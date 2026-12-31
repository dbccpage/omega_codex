import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnitClasses
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatReductionShapes
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LevelTwoDeterminant
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
open EllipticTateModule (ez um md)
open TotallyRealModularity.G (EigenvalueRatioOrderGt repOverIntegralClosure)
noncomputable section
namespace TotallyRealModularity.CrystallineReductionInertia
variable {l : ℕ} [hl : Fact l.Prime]

theorem unip {M : GL (Fin 2) (ZMod l)} (t : M.val.trace = 2) (d : M.val.det = 1) : M ^ l = 1 := by
  have e : (M.val - 1) ^ 2 = 0 := by
    rw [trace_fin_two] at t
    rw [det_fin_two] at d
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination M.val 0 0 * t - d
    · linear_combination M.val 0 1 * t
    · linear_combination M.val 1 0 * t
    · linear_combination M.val 1 1 * t - d
  have := sub_pow_char_of_commute l (Commute.one_right M.val)
  rw [pow_eq_zero_of_le hl.out.two_le e, one_pow] at this
  exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact (sub_eq_zero.1 this.symm))

theorem grp {Γ K : Type} [Group Γ] [Field K] (i : ZMod l →+* K) (I : Subgroup Γ) (R : Γ → GL (Fin 2) (ZMod l)) (v : Γ → K)
    (hR : ∀ a ∈ I, ∀ b ∈ I, R (a * b) = R a * R b) (hv : ∀ a ∈ I, ∀ b ∈ I, v (a * b) = v a * v b) (v1 : v 1 = 1)
    {g : Γ} (hg : g ∈ I) (gen : ∀ x ∈ I, ∃ m : ℕ, v x = v g ^ m) {a b m₀ : ℕ}
    (tr : ∀ x ∈ I, i (R x).val.trace = v x ^ a + v x ^ b) (dt : ∀ x ∈ I, i (R x).val.det = v x ^ a * v x ^ b)
    (ne : ∀ m, 0 < m → m ≤ m₀ → v g ^ (m * a) ≠ v g ^ (m * b)) :
    EigenvalueRatioOrderGt m₀ (R g) ∧ (¬ l ∣ Nat.card (R '' (I : Set Γ)) → ∀ x ∈ I, ∃ m : ℕ, R x = R g ^ m) := by
  let r : I →* GL (Fin 2) (ZMod l) := MonoidHom.mk' (fun x => R x) fun a b => hR _ a.2 _ b.2
  let w : I →* K := ⟨⟨fun x => v x, v1⟩, fun a b => hv _ a.2 _ b.2⟩
  have rp : ∀ m : ℕ, R (g ^ m) = R g ^ m := fun m => map_pow r ⟨g, hg⟩ m
  have wp : ∀ m : ℕ, v (g ^ m) = v g ^ m := fun m => map_pow w ⟨g, hg⟩ m
  refine ⟨fun m m0 m1 e => ne m m0 m1 ?_, fun hc x hx => ?_⟩
  · have := congrArg i e
    rw [← rp, map_pow, map_mul, tr _ (I.pow_mem hg m), dt _ (I.pow_mem hg m), wp, map_ofNat] at this
    rw [pow_mul, pow_mul, ← sub_eq_zero]
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination this)
  · obtain ⟨m, hm⟩ := gen x hx
    refine ⟨m, ?_⟩
    set y : I := ⟨x, hx⟩ * (⟨g, hg⟩ ^ m)⁻¹ with hy
    have y1 : v y = 1 := by
      change w y = 1
      rw [hy, map_mul, show w ⟨x, hx⟩ = w (⟨g, hg⟩ ^ m) from hm.trans (wp m).symm, ← map_mul, mul_inv_cancel, map_one]
    have u : r y ^ l = 1 := unip (i.injective (by rw [map_ofNat]; erw [tr _ y.2, y1]; norm_num))
      (i.injective (by rw [map_one]; erw [dt _ y.2, y1]; norm_num))
    have c : r y ^ Nat.card (R '' (I : Set Γ)) = 1 := by
      have e : (r.range : Set _) = R '' (I : Set Γ) := Set.ext fun z =>
        ⟨fun ⟨x, e⟩ => ⟨x, x.2, e⟩, fun ⟨x, h, e⟩ => ⟨⟨x, h⟩, e⟩⟩
      rw [← e]
      exact congrArg Subtype.val (pow_card_eq_one' (G := r.range) (x := ⟨r y, y, rfl⟩))
    have o : r y = 1 := by
      have := pow_gcd_eq_one.2 ⟨u, c⟩
      rwa [(hl.out.coprime_iff_not_dvd.2 hc).gcd_eq_one, pow_one] at this
    rw [hy, map_mul, map_inv, map_pow, mul_inv_eq_one] at o
    exact o

theorem chK : CharP (kl l) l := (CharP.charP_iff_prime_eq_zero hl.out).2 (by
  rw [← map_natCast (residue (Ol l))]
  exact LocalLiftingRing.res_eq_zero.2 (by simpa using TotallyRealModularity.FontaineLaffaille.v.np1 (p := l)))

theorem residue_zO_eq_toZMod (i : ZMod l →+* kl l) (z : ℤ_[l]) : residue (Ol l) (EllipticTateModule.zO l z) = i (PadicInt.toZMod z) :=
  have := chK (l := l)
  DFunLike.congr_fun (LarsenPink.TameInertiaTriangularForm.padicInt_ringHom_ext_of_charP ((residue (Ol l)).comp (EllipticTateModule.zO l)) (i.comp PadicInt.toZMod)) z

theorem red_zR_eq_map (i : ZMod l →+* kl l) (ρ : Rep 2 ℤ_[l]) (g : G) :
    red (repOverIntegralClosure ρ) g = GeneralLinearGroup.map i (md ρ g) := Units.ext (Matrix.ext fun _ _ => residue_zO_eq_toZMod i _)

theorem pow_ne_pow_of_isPrimitiveRoot {K : Type} [Field K] {x : K} {N s t : ℕ} (h : IsPrimitiveRoot x N) (s0 : s < t) (t0 : t < N) :
    x ^ s ≠ x ^ t := fun e => s0.ne (h.pow_inj (s0.trans t0) t0 e)

theorem bt {K : Type} [Field K] {M : Matrix (Fin 2) (Fin 2) K} (h : M 1 0 = 0) : M.BlockTriangular id := fun a b hab => by
  fin_cases a <;> fin_cases b <;> first | exact h | simp at hab

theorem cp2 {K : Type} [Field K] {M : Matrix (Fin 2) (Fin 2) K} {c : K}
    (h : M.charpoly = (Polynomial.X - 1) * (Polynomial.X - Polynomial.C c)) : M.trace = 1 + c ∧ M.det = 1 * c := by
  rw [charpoly_fin_two] at h
  have a := congrArg (Polynomial.eval 0) h
  have b := congrArg (Polynomial.eval 1) h
  simp at a b
  exact ⟨by linear_combination a - b, by rw [a, one_mul]⟩

theorem norm0 {A : Type} [CommRing A] [Algebra ℤ_[l] A] {X : GL (Fin 2) A} {μ : Fin 2 → ℕ} {u : ℕ} {σ Y}
    (F1 : IsFontaineLaffaille (p := l) u X μ σ Y) (hw' : ({(μ 0 : ℤ), (μ 1 : ℤ)} : Multiset ℤ) = {0, (u : ℤ)}) :
    ∃ X' Y', IsFontaineLaffaille (p := l) u X' ![0, u] σ Y' := by
  have : μ 0 = 0 ∧ μ 1 = u ∨ μ 0 = u ∧ μ 1 = 0 := by
    have s := congrArg Multiset.sum hw'
    have t := congrArg Multiset.prod hw'
    simp at s t
    omega
  rcases this with ⟨a, b⟩ | ⟨a, b⟩
  · obtain rfl : μ = ![0, u] := funext fun j => by fin_cases j <;> simp [a, b]
    exact ⟨_, _, F1⟩
  · have e : μ ∘ Equiv.swap 0 1 = ![0, u] := funext fun j => by fin_cases j <;> simp [a, b]
    exact ⟨_, _, e ▸ FontaineLaffailleLifts.IsFontaineLaffaille.perm F1 (Equiv.swap 0 1)⟩

variable {k : Fld} {P : Ideal Zb} {ρ : Rep 2 ℤ_[l]} {u m₀ : ℕ}
theorem ord (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) (u0 : 0 < u) (hC : m₀ * u + 1 < l) (hom : IsHom (Ine P) (md ρ))
    (h : ∀ g ∈ Ine P, (md ρ g).val.charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (((um l (ez l g))⁻¹ ^ u : (ZMod l)ˣ) : ZMod l))) :
    ∃ g ∈ Ine P, EigenvalueRatioOrderGt m₀ (md ρ g) ∧
      (¬ l ∣ Nat.card (md ρ '' (Ine P : Set G)) → ∀ x ∈ Ine P, ∃ m : ℕ, md ρ x = md ρ g ^ m) := by
  obtain ⟨c, hc⟩ := IsCyclic.exists_monoid_generator (α := (ZMod l)ˣ)
  have oc : orderOf c = l - 1 := by
    rw [orderOf_eq_card_of_forall_mem_powers hc, Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨z, hz⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) (c⁻¹ : (ZMod l)ˣ)
  have zu : IsUnit z := by
    by_contra hn
    have : z ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by rw [PadicInt.ker_toZMod]; exact hn
    exact (c⁻¹).ne_zero (hz ▸ this)
  obtain ⟨g, hg, e⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP hlP zu.unit
  have eg : (um l (ez l g))⁻¹ = c := by
    rw [inv_eq_iff_eq_inv, e]; exact Units.ext hz
  have em : ∀ a b, ez l (a * b) = ez l a * ez l b := fun a b => map_mul (cyclotomicCharacter Qb l) a.toRingEquiv b.toRingEquiv
  have e1 : ez l 1 = 1 := map_one (cyclotomicCharacter Qb l)
  refine ⟨g, hg, grp (RingHom.id _) (Ine P) (md ρ) (fun x => (((um l (ez l x))⁻¹ : (ZMod l)ˣ) : ZMod l)) hom
    (fun a _ b _ => by rw [em, map_mul, mul_inv, Units.val_mul]) (by simp [e1]) hg (a := 0) (b := u) (fun x _ => ?_)
    (fun x hx => ?_) (fun x hx => ?_) fun m m0 m1 => ?_⟩
  · obtain ⟨m, hm⟩ := hc (um l (ez l x))⁻¹
    exact ⟨m, by simp only [eg, ← hm, Units.val_pow_eq_pow_val]⟩
  · rw [pow_zero, ← Units.val_pow_eq_pow_val]; exact (cp2 (h x hx)).1
  · rw [pow_zero, ← Units.val_pow_eq_pow_val]; exact (cp2 (h x hx)).2
  · have p : IsPrimitiveRoot (c : ZMod l) (l - 1) := IsPrimitiveRoot.coe_units_iff.2 (oc ▸ IsPrimitiveRoot.orderOf c)
    simp only [eg]
    have := Nat.mul_le_mul_right u m1
    exact pow_ne_pow_of_isPrimitiveRoot p (by simpa using ⟨m0, u0⟩) (by omega)

open TotallyRealModularity.FontaineLaffaille.v in
theorem sup {j : Qb →+* Ql l} (hP : P.IsMaximal) (hj : Ind j P) (u0 : 0 < u) (hC : m₀ * u + 1 < l)
    (hom : IsHom (Ine P) (md ρ)) (i : ZMod l →+* kl l)
    (h : ∀ π : Qp l, π ^ (l ^ 2 - 1) = l → ∀ γ, Deg γ 0 0 → ∃ n m : ℕ,
      ‖(n : Qp l) - (om π γ ^ u + (om π γ ^ u) ^ l)‖ < 1 ∧ ‖(m : Qp l) - om π γ ^ u * (om π γ ^ u) ^ l‖ < 1 ∧
      i (md ρ (res j γ⁻¹)).val.trace = n ∧ i (md ρ (res j γ⁻¹)).val.det = m) :
    ∃ g ∈ Ine P, EigenvalueRatioOrderGt m₀ (md ρ g) ∧
      (¬ l ∣ Nat.card (md ρ '' (Ine P : Set G)) → ∀ x ∈ Ine P, ∃ m : ℕ, md ρ x = md ρ g ^ m) := by
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (l : Qp l) (n := l ^ 2 - 1) (Nat.pos_of_ne_zero (TotallyRealModularity.FontaineLaffaille.h.n0 cop))
  obtain ⟨ω, hω, -⟩ := exists_isPrimitiveRoot_sq_sub_one_galois_orbit (p := l)
  have N0 : NeZero (l ^ 2 - 1) := ⟨TotallyRealModularity.FontaineLaffaille.h.n0 cop⟩
  have Tω : ∀ s : ℕ, TotallyRealModularity.FontaineLaffaille.h.Tm (ω ^ s) := fun s => ⟨_, cop, by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]⟩
  have nω : ‖ω‖ ≤ 1 := by simpa using (Tω 1).n.le
  obtain ⟨g₀, d₀, e₀⟩ := exists_om_eq_of_pow_eq_one hπ hω.pow_eq_one
  have hinv : ∀ {g : PadicHodge.Γ l}, g ∈ PadicHodge.Z.InertiaSubgroup₂ l → Deg g⁻¹ 0 0 := fun h => (PadicHodge.Z.InertiaSubgroup₂ l).inv_mem h
  have ine : ∀ {g : PadicHodge.Γ l}, g ∈ PadicHodge.Z.InertiaSubgroup₂ l → res j g ∈ Ine P := fun h => ((trans l).ine P j _ hj).2 h
  have np : ∀ {x : Qp l}, ‖x‖ ≤ 1 → ∀ s : ℕ, ‖x ^ s‖ ≤ 1 := fun h s => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
  obtain ⟨a, b⟩ := grp (m₀ := m₀) i (PadicHodge.Z.InertiaSubgroup₂ l) (fun γ => md ρ (res j γ)) (fun γ => rs (om π γ⁻¹))
    (fun a ha b hb => by rw [map_mul, hom _ (ine ha) _ (ine hb)])
    (fun g _ k hk => by rw [_root_.mul_inv_rev, levelTwoCharacter_mul_of_inertia hπ (hinv hk), padicResidue_mul (norm_levelTwoCharacter_le_one hπ _) (norm_levelTwoCharacter_le_one hπ _), mul_comm])
    (by simp [om, div_self (pi0 hπ), padicResidue_one]) (g := g₀⁻¹) (hinv d₀) (a := u) (b := u * l)
    (fun g _ => by
      obtain ⟨s, -, e⟩ := hω.eq_pow_of_pow_eq_one (levelTwoCharacter_pow_sq_sub_one hπ g⁻¹)
      exact ⟨s, by simp only [inv_inv, e₀]; rw [← e, padicResidue_pow nω]⟩)
    (fun x hx => by
      obtain ⟨n, m, n1, -, n2, -⟩ := h π hπ _ (hinv hx)
      have o := np (norm_levelTwoCharacter_le_one hπ x⁻¹) u
      rw [inv_inv] at n2
      rw [n2, ← padicResidue_natCast, padicResidue_eq_of_norm_sub_lt_one (nat_le n) (TotallyRealModularity.FontaineLaffaille.h.norm_add_le_of_le₅ o (np o l)) n1, padicResidue_add o (np o l), padicResidue_pow o, padicResidue_pow (norm_levelTwoCharacter_le_one hπ _), pow_mul])
    (fun x hx => by
      obtain ⟨n, m, -, n1, -, n2⟩ := h π hπ _ (hinv hx)
      have o := np (norm_levelTwoCharacter_le_one hπ x⁻¹) u
      rw [inv_inv] at n2
      rw [n2, ← padicResidue_natCast, padicResidue_eq_of_norm_sub_lt_one (nat_le m) (by rw [norm_mul]; exact mul_le_one₀ o (norm_nonneg _) (np o l)) n1,
        padicResidue_mul o (np o l), padicResidue_pow o, padicResidue_pow (norm_levelTwoCharacter_le_one hπ _), pow_mul])
    (fun m m0 m1 e => by
      simp only [inv_inv, e₀, ← padicResidue_pow nω] at e
      have h1 := Nat.mul_le_mul_right u m1
      have h2 := Nat.mul_pos m0 u0
      refine pow_ne_pow_of_isPrimitiveRoot hω ?_ ?_ (eq_of_Tm_of_rs_eq (Tω _) (Tω _) e)
      · rw [← mul_assoc]; nlinarith
      · rw [← mul_assoc, lt_tsub_iff_right]; nlinarith)
  refine ⟨_, ine (hinv d₀), a, fun hc x hx => ?_⟩
  obtain ⟨γ, rfl, d⟩ := TotallyRealModularity.FontaineLaffaille.w.exists_res_eq_of_mem_inertia hP hj hx
  refine b ?_ γ d
  rwa [show (fun γ => md ρ (res j γ)) '' (PadicHodge.Z.InertiaSubgroup₂ l : Set (PadicHodge.Γ l)) = md ρ '' (Ine P : Set G) from Set.ext fun z =>
    ⟨fun ⟨x, h, e⟩ => ⟨_, ine h, e⟩, fun ⟨x, h, e⟩ => by
    obtain ⟨γ, rfl, d⟩ := TotallyRealModularity.FontaineLaffaille.w.exists_res_eq_of_mem_inertia hP hj h
    exact ⟨γ, d, e⟩⟩]

theorem cl2 (hT : ∀ X : GL (Fin 2) (kl l), (∀ g ∈ loc k P, (LocalLiftingRing.cj X (red (repOverIntegralClosure ρ)) g).val.BlockTriangular id) →
    ∀ g ∈ Ine P, ∀ ε : Ol l, (ε : Ql l) * eps l g = 1 →
    (red (repOverIntegralClosure ρ) g).val.charpoly = ∏ i, (Polynomial.X - Polynomial.C (residue (Ol l) ε ^ ![0, u] i))) (i : ZMod l →+* kl l)
    (X : GL (Fin 2) (kl l)) (hX : ∀ g ∈ loc k P, (X * red (repOverIntegralClosure ρ) g * X⁻¹).val 1 0 = 0) (g : G) (hg : g ∈ Ine P) :
    (md ρ g).val.charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (((um l (ez l g))⁻¹ ^ u : (ZMod l)ˣ) : ZMod l)) := by
  have := hT X (fun g hg => bt (hX g hg)) g hg (EllipticTateModule.zO l ((ez l g)⁻¹ : ℤ_[l]ˣ)) (by
      change ((EllipticTateModule.zO l ((ez l g)⁻¹ : ℤ_[l]ˣ) * EllipticTateModule.zO l (ez l g : ℤ_[l]ˣ) : Ol l) : Ql l) = 1
      rw [← map_mul, Units.inv_mul, map_one]; rfl)
  have e : (md ρ g).val.map i = (AutomorphyLiftingStatement.red (repOverIntegralClosure ρ) g).val := (congrArg Units.val (red_zR_eq_map i ρ g)).symm
  refine Polynomial.map_injective i i.injective ?_
  rw [← Matrix.charpoly_map, e, this, residue_zO_eq_toZMod i, Fin.prod_univ_two, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, Polynomial.map_C, ← map_inv, Units.val_pow_eq_pow_val, map_pow i]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, map_one]
  rfl
end TotallyRealModularity.CrystallineReductionInertia

namespace TotallyRealModularity.G
open TotallyRealModularity.CrystallineReductionInertia
theorem inU : CrystallineInertiaParallelWeight := by
  intro u m₀ u0
  obtain ⟨C, hT⟩ := TameTaylorWilesSystems.fLtame fLex fLmor fontaineLaffailleCrystalline_holds fLsub' fLess' 2 u
  refine ⟨C + 4 * u + 7 + m₀ * u, fun l hl k P ρ hC fd hP hlP hD hR hc hdr => ?_⟩
  have := chK (l := l)
  let i : ZMod l →+* kl l := ZMod.castHom (dvd_refl l) (kl l)
  have il : ∀ {g}, g ∈ Ine P → g ∈ loc k P := fun h => ⟨Ine_le_Dec P h, hD (Ine_le_Dec P h)⟩
  have mi : Function.Injective (GeneralLinearGroup.map i : GL (Fin 2) (ZMod l) → _) := fun a b e =>
    Units.ext (Matrix.ext fun x y => i.injective (congrArg (fun M : GL (Fin 2) (kl l) => M.val x y) e))
  have hom : IsHom (loc k P) (md ρ) := fun a ha b hb => mi (by
    rw [map_mul, ← red_zR_eq_map, ← red_zR_eq_map, ← red_zR_eq_map, AutomorphyLiftingStatement.red, AutomorphyLiftingStatement.red, AutomorphyLiftingStatement.red, hR.1 a ha b hb, map_mul])
  have hI : IsHom (Ine P) (md ρ) := fun a ha b hb => hom a (il ha) b (il hb)
  have two := cl2 (hT l k P (repOverIntegralClosure ρ) ![0, u] · (by omega) ⟨fd, hP, hlP⟩ hD (fun i => by fin_cases i <;> simp) hc hdr) i
  refine ⟨?_, two⟩
  obtain ⟨j, hj⟩ := (trans l).ex P hP hlP
  obtain ⟨E, σ, X, μ, Y, fE, e, hf, hdr'⟩ := Fr.exists_isFontaineLaffaille (h := u) (fLess' l) (fontaineLaffailleCrystalline_holds l) (by omega) ⟨fd, hP, hlP⟩ hD hj
    ⟨hc, _, hdr, fun _ _ x hx => by simp at hx; rcases hx with rfl | rfl <;> simp⟩
  have hw : (Finset.univ.val.map fun i => (μ i : ℤ)) = {0, (u : ℤ)} := (deRhamWithHodgeTateWeights.ht hdr' hj 1).uniq (deRhamWithHodgeTateWeights.ht hdr hj 1)
  have := Fr.fin_res E
  have F1 := AinfFrobeniusEquations.IsFontaineLaffaille.map (AinfFrobeniusEquations.res l (OE E)) hf
  obtain ⟨X', Y', F⟩ := norm0 F1 hw
  have re := TotallyRealModularity.FontaineLaffaille.w.red_eq e
  generalize BreuilKisin.psh (AinfFrobeniusEquations.res l (OE E)).toRingHom σ = σb at F re
  by_cases h0 : X'.val 0 0 = 0
  · refine sup hP hj u0 (by omega) hI i fun π hπ γ d => ?_
    obtain ⟨n, m, n1, m1, n2, m2⟩ := ssU (by omega) F h0 hπ d
    have mem : ∀ γ, res j γ ∈ loc k P := fun γ => ⟨LarsenPink.res_dec hj γ, hD (LarsenPink.res_dec hj γ)⟩
    have o : md ρ 1 = 1 := by simpa using hom 1 (one_mem _) 1 (one_mem _)
    have iv : md ρ (res j γ⁻¹) = (md ρ (res j γ))⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [← hom _ (mem _) _ (mem _), ← map_mul, inv_mul_cancel, map_one, o])
    have q : (md ρ (res j γ⁻¹)).val.map i = (σb γ)⁻¹.val.map (Fr.iota E) := congrArg Units.val
      (show GeneralLinearGroup.map i _ = GeneralLinearGroup.map (Fr.iota E) _ by rw [iv, map_inv, map_inv, re, red_zR_eq_map i])
    refine ⟨n, m, n1, m1, ?_, ?_⟩
    · rw [AddMonoidHom.map_trace, q, ← AddMonoidHom.map_trace, n2, map_natCast]
    · rw [RingHom.map_det, RingHom.mapMatrix_apply, q, ← RingHom.mapMatrix_apply, ← RingHom.map_det, m2, map_natCast]
  · obtain ⟨T, t⟩ := triU u0 (by omega) F h0
    refine ord hP hlP u0 (by omega) hI (two (GeneralLinearGroup.map (Fr.iota E) T) fun g hg => ?_)
    obtain ⟨γ, rfl⟩ := LarsenPink.res_surj hP hj hg.1
    rw [← re, ← map_inv, ← map_mul, ← map_mul]
    exact (congrArg (Fr.iota E) (t γ)).trans (map_zero _)
end TotallyRealModularity.G
