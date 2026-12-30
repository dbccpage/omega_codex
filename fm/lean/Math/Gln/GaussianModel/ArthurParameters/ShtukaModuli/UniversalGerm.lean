import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Contraction
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.IsomorphismsAndDivisors

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}

theorem Family.le_ker [IsLocalRing R] (π : R →ₐ[𝔊.k] 𝔊.k) (x : Family R 𝔖) : x.J ≤ RingHom.ker π :=
  (IsAdicComplete.le_jacobson_bot x.J).trans (sInf_le ⟨bot_le, RingHom.ker_isMaximal_of_surjective π fun c => ⟨_, π.commutes c⟩⟩)

def Family.at (x : Family R 𝔖) (a : R →ₐ[𝔊.k] S) (le : x.J ≤ RingHom.ker a) : Path S 𝔖 :=
  ⟨x.map a, (x.family_chamber_map ..).trans (map_eq_of_le (Ideal.Quotient.mkₐ_surjective _ _) (fun _ h => le (Ideal.Quotient.eq_zero_iff_mem.1 h)) x.frob)⟩

@[simp] theorem Family.at_toShtuka (x : Family R 𝔖) (a : R →ₐ[𝔊.k] S) (le) : (x.at a le).toShtuka = x.map a := rfl

theorem Shtuka.exists_fixed (π : R →ₐ[𝔊.k] 𝔊.k) (unit : ∀ c, π c ≠ 0 → IsUnit c) (x z : Shtuka R 𝔖) {κ} (mem : κ ∈ G.I (𝔊.disc 𝔊.k))
    (near : ∀ j ≤ w.length, (𝔊.map π (x.rel j))⁻¹ * 𝔊.σ κ * 𝔊.map π (z.rel j) ∈ G.I (𝔊.disc 𝔊.k))
    (last : (𝔊.map π (x.rel w.length))⁻¹ * 𝔊.σ κ * 𝔊.map π (z.rel w.length) = κ) (N : ℕ) :
    ∃ (k k' : GL n (𝔊.Δ R)) (y : ℕ → R), 𝔊.incl k ∈ G.I (𝔊.disc R) ∧ (∀ j, π (y j) = 0) ∧
      GeneralLinearGroup.map (Δ.map (Ideal.Quotient.mkₐ 𝔊.k (RingHom.ker π ^ N))) k = .map (Δ.map (Ideal.Quotient.mkₐ 𝔊.k (RingHom.ker π ^ N))) k' ∧
      letI i (j) := (x.rel j)⁻¹ * 𝔊.incl k * 𝔊.incl z.h * G.chain (𝔊.disc R) w (deformedGallery z.μ fun j => Δ.teich 𝔊 (y j)) j
      (∀ j ≤ w.length, 𝔊.σ (i j) ∈ G.I (𝔊.disc R)) ∧ 𝔊.map π (i w.length) = κ ∧ 𝔊.incl k' = 𝔊.σ (i w.length) := by
  let K := {k : GL n (𝔊.Δ R) // 𝔊.incl k ∈ G.I (𝔊.disc R) ∧ 𝔊.map π (𝔊.incl k) = 𝔊.σ κ}
  have exist (k : K) := exists_bends 𝔖 π unit (μ := x.μ) (ν := z.μ) (mul_mem (inv_mem (mul_mem k.2.1 z.mem)) x.mem) fun j l => by
    simpa [rel, k.2.2, mul_assoc] using near j l
  choose y zero bends using exist
  let i (k : K) (j) := (x.rel j)⁻¹ * 𝔊.incl k.1 * 𝔊.incl z.h * G.chain (𝔊.disc R) w (deformedGallery z.μ fun j => Δ.teich 𝔊 (y k j)) j
  have int (k : K) (j) (l : j ≤ w.length) : 𝔊.σ (i k j) ∈ G.I (𝔊.disc R) := by simpa [i, rel, mul_assoc] using bends k j l
  have res (k : K) : 𝔊.map π (i k w.length) = κ := by
    rw [← last]; simp [i, k.2.2, map_chain, gallery_map_bend, zero, rel, mul_assoc]
  have next (k : K) : ∃ k' : K, 𝔊.incl k'.1 = 𝔊.σ (i k w.length) :=
    have ⟨k', e⟩ := exists_incl (int k _ le_rfl); ⟨⟨k', e ▸ int k _ le_rfl, by rw [e, Ground.map_σ, res]⟩, e⟩
  choose F eF using next
  suffices ∀ N, ∃ k : K, GeneralLinearGroup.map (Δ.map (Ideal.Quotient.mkₐ 𝔊.k (RingHom.ker π ^ (N + 1)))) k.1 =
      .map (Δ.map (Ideal.Quotient.mkₐ 𝔊.k (RingHom.ker π ^ (N + 1)))) (F k).1 from
    have ⟨k, e⟩ := this N
    ⟨k.1, (F k).1, y k, k.2.1, zero k, Units.ext (Matrix.ext fun a b => Δ.ext fun v => by
      have := congr(($e a b).digit v)
      simp [Ideal.Quotient.eq] at this ⊢
      exact Ideal.pow_le_pow_right N.le_succ this), int k, res k, eF k⟩
  intro N
  induction N with
  | zero =>
    obtain ⟨k, e⟩ := exists_incl (map_mem (Algebra.ofId _ R) (σ_mem mem))
    let k : K := ⟨k, e ▸ map_mem _ (σ_mem mem), by simp [e]⟩
    have := incl_injective ((incl_map π _).trans (k.2.2.trans ((incl_map π _).trans (F k).2.2).symm))
    refine ⟨k, Units.ext (Matrix.ext fun a b => Δ.ext fun v => ?_)⟩
    simpa [Ideal.Quotient.eq, sub_eq_zero] using congr(($this a b).digit v)
  | succ N ih =>
    obtain ⟨k, e⟩ := ih
    have same := Bends.congr (Ideal.Quotient.mkₐ 𝔊.k (RingHom.ker π ^ (N + 1))) 𝔖 (y := y k) (k := (k.1 * z.h)⁻¹ * ((F k).1 * z.h))
      (by simpa [mul_assoc] using bends k) (bends (F k)) (by
        simp only [map_mul, map_inv]; exact mul_mem (inv_mem (mul_mem k.2.1 z.mem)) (mul_mem (F k).2.1 z.mem)) (by simp [e, mul_assoc])
    refine ⟨F k, ((((cong_self (x.within_rel w.length).inv).mul (cong_incl e)).mul (cong_incl (k := z.h) rfl)).mul (chain_bend_teich_congruent z.μ same)).σ
      (by have := 𝔖.four_le; omega) (by have := 𝔖.short le_rfl; omega) (eF k) (eF _) _ fun c h => ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_le_pow_right (n := (N + 1) * 2) (by omega)
      (pow_mul (RingHom.ker π) .. ▸ Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.1 h) 2))

theorem Family.exists_classify [IsLocalRing R] (π : R →ₐ[𝔊.k] 𝔊.k) (x : Family R 𝔖) (z : Path 𝔊.k 𝔖) {δ} (mem : δ ∈ 𝔖.Γ)
    (near : ∃ γ ∈ G.points 𝔊.F.K, (𝔊.disc R).Within (3 * (G.stride * 𝔖.radius)) ((𝔊.const R γ)⁻¹ * x.frame))
    (moves : ∀ j ≤ w.length, (𝔊.const _ δ * 𝔊.map π (x.ch j))⁻¹ * z.ch j ∈ G.I (𝔊.disc 𝔊.k)) (N : ℕ) :
    ∃ (y : Fin w.length → R) (u : Fin w.length → Rˣ) (φ : MvPowerSeries (Fin w.length) 𝔊.k →ₐ[𝔊.k] R ⧸ RingHom.ker π ^ N),
      (∀ j, π (y j) = 0 ∧ φ (.X j) = y j ∧ (z.moves j = 0 →
        Associated (x.moves j ^ 𝔊.q) (y j ^ 𝔊.q) ∧ (z.μ j 0 0).res ^ 𝔊.q = π (u j * (x.μ j 0 0).res ^ 𝔊.q))) ∧
        ∀ e f, IsSection e f → φ (f z.deform) ^ 𝔊.q = ((∏ j, u j ^ e j : Rˣ) * f x ^ 𝔊.q : R) := by
  have frob : 𝔊.map π (x.ch w.length) = 𝔊.map π x.frame := by simpa using (x.at π (x.le_ker π)).frob
  have unit (c) (ne : π c ≠ 0) : IsUnit c := IsLocalRing.notMem_maximalIdeal.1 <|
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π fun c => ⟨_, π.commutes c⟩) ▸ ne
  have eq (j) : (𝔊.map π (x.rel j))⁻¹ * 𝔊.σ ((𝔊.const _ δ * 𝔊.map π x.frame)⁻¹ * z.frame) * 𝔊.map π ((z.toShtuka.map (Algebra.ofId _ R)).rel j) =
      (𝔊.const _ δ * 𝔊.map π (x.ch j))⁻¹ * z.ch j := by simp [Shtuka.ch, mul_assoc]
  obtain ⟨k, k', y, mk, zero, cong, int, res, ek⟩ := x.exists_fixed π unit (z.toShtuka.map (Algebra.ofId _ R)) (κ := (𝔊.const _ δ * 𝔊.map π x.frame)⁻¹ * z.frame)
    (by simpa only [frob, z.frob] using moves _ le_rfl) (fun j l => eq j ▸ moves j l) (by rw [eq, frob, z.frob]) N
  dsimp only at int res ek
  set ν := deformedGallery (z.toShtuka.map (Algebra.ofId _ R)).μ fun j => Δ.teich 𝔊 (y j)
  set h := (z.toShtuka.map (Algebra.ofId _ R)).h
  have mh : 𝔊.incl h ∈ _ := (z.toShtuka.map (Algebra.ofId _ R)).mem
  obtain ⟨κ, eκ⟩ : ∃ κ, (x.rel w.length)⁻¹ * 𝔊.incl k * 𝔊.incl h * G.chain (𝔊.disc R) w ν w.length = κ := ⟨_, rfl⟩
  have mk' := ek ▸ int _ le_rfl
  rw [eκ] at res ek
  let s : Shtuka R 𝔖 := ⟨k'⁻¹ * k * h, by simpa using mul_mem (mul_mem (inv_mem mk') mk) mh, ν, 𝔊.const R δ * x.frame * κ,
    mul_mem (mul_mem (const_mem (𝔖.lattice.le mem)) x.scheme) (eκ ▸ mul_mem (mul_mem (mul_mem (inv_mem (x.rel_mem _)) mk.1) mh.1) (G.chain_mem _ _ _ _)), by
      obtain ⟨γ, m, b⟩ := near
      refine ⟨δ * γ, mul_mem (𝔖.lattice.le mem) m, ?_⟩
      have := eκ ▸ (((x.within_rel w.length).inv.mul (within_of_mem mk)).mul (within_of_mem mh)).mul (G.within_chain _ w ν w.length)
      convert (b.mul this).mono (c' := 4 * (G.stride * 𝔖.radius)) (by have := 𝔖.short le_rfl; omega) using 1
      simp [mul_assoc]⟩
  have rel (j) : (x.rel j)⁻¹ * 𝔊.σ κ * s.rel j = (x.rel j)⁻¹ * 𝔊.incl k * 𝔊.incl h * G.chain (𝔊.disc R) w ν j := by
    rw [← ek, Shtuka.rel.eq_1 s]; simp [s, mul_assoc]
  have last : 𝔊.σ κ * s.rel w.length = x.rel w.length * κ := inv_mul_eq_iff_eq_mul.1 (by rw [← mul_assoc, rel, eκ])
  let x' : Family R 𝔖 := ⟨s, x.J, x.radical, by
    rw [show s.ch w.length = 𝔊.const R δ * x.ch w.length * κ by simp only [Shtuka.ch, mul_assoc, ← last]; simp [s, mul_assoc]]
    simp [s, x.frob]⟩
  obtain ⟨i, -⟩ := Shtuka.exists_iso (J := x.J) κ last (fun j l => rel j ▸ int j l) ⟨δ, mem, rfl⟩
  let a := Ideal.Quotient.mkₐ 𝔊.k (RingHom.ker π ^ N)
  let 𝔫 := (RingHom.ker π).map a
  have nil : 𝔫 ^ N = 0 := (Ideal.map_pow ..).symm.trans (Ideal.map_quotient_self _)
  have rad : 𝔫.IsRadical := by
    obtain e | m := (RingHom.ker π).map_eq_top_or_isMaximal_of_surjective a Ideal.Quotient.mk_surjective
      (RingHom.ker_isMaximal_of_surjective π fun c => ⟨_, π.commutes c⟩)
    exacts [fun _ _ => e.ge trivial, m.isPrime.isRadical]
  have subst : MvPowerSeries.HasSubst fun j : Fin w.length => (.C (a (y j)) : MvPowerSeries Empty _) :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun j => ⟨N, by simpa [nil] using Ideal.pow_mem_pow (I := 𝔫) (Ideal.mem_map_of_mem a (zero j)) N⟩
  obtain ⟨φ, eφ⟩ : ∃ φ : MvPowerSeries (Fin w.length) 𝔊.k →ₐ[𝔊.k] _, ∀ j, φ (.X j) = a (y j) :=
    ⟨origin.comp (MvPowerSeries.substAlgHom subst), by simp [MvPowerSeries.subst_X subst]⟩
  have const : φ.comp (IsScalarTower.toAlgHom 𝔊.k 𝔊.k _) = Algebra.ofId .. := Subsingleton.elim ..
  refine ⟨fun j => y j, i.u, φ, fun j => ⟨zero j, eφ j, fun still => ⟨?_, ?_⟩⟩, fun e f p => .trans ?_ (congrArg a (p.iso (y := x') i rfl))⟩
  · have det := congr(($(SL2.det_eq (z.μ j))).res)
    simp only [map_sub, map_mul, map_one, show (z.μ j 1 0).res = 0 from still, mul_zero, sub_zero] at det
    have : s.moves j = algebraMap _ _ (z.μ j 1 1).res * y j := by
      simp only [Shtuka.moves, s, ν, deformedGallery, SL2.mul_apply]; simp [show (z.μ j 1 0).res = 0 from still]
    refine (associated_unit_mul_right _ _ (char w[j].aff.root.wt (i.z j) * i.u j).isUnit).trans ?_
    rw [Units.val_mul, ← i.moves j, this, mul_pow]
    exact associated_unit_mul_left _ _ (((IsUnit.of_mul_eq_one_right _ det).map _).pow _)
  · obtain ⟨c, -, e⟩ := i.exists_shear j
    rw [← e]; simp only [Shtuka.moves, s, ν, deformedGallery, SL2.mul_apply]; simp [show (z.μ j 1 0).res = 0 from still, zero, q_pos.ne']
  · rw [map_pow]
    refine congrArg (· ^ 𝔊.q) <| p.congr φ a (x := z.deform) (y := x') ⟨N, nil⟩ rad (ker_constantCoeff.le.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun j =>
      Ideal.mem_comap.2 (eφ j ▸ Ideal.mem_map_of_mem a (zero j))))) ((x.le_ker π).trans Ideal.le_comap_map) ?_ (fun j l => ?_) ?_
    · refine .trans ?_ (congrArg Units.val (show GeneralLinearGroup.map (Δ.map a) h = .map (Δ.map a) (k'⁻¹ * k * h) by simp [a, cong]))
      ext1; simp [Path.deform, const, h]
    · simp only [Path.deform, x', s, ν, deformedGallery, map_mul, SL2.map_lower, Δ.map_teich, Path.coordinate, l, dite_true, eφ]
      congr 1; ext; simp [const]
    · refine .trans (by simp [Path.deform, AlgHom.comp_assoc, const]) (map_eq_of_le (a := π) (fun c => ⟨_, π.commutes c⟩)
        (fun c h => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem a h)) (g := 𝔊.map (Algebra.ofId _ R) z.frame) ?_)
      simp [x', s, res, mul_assoc]

end ArthurParameters.Carrier
