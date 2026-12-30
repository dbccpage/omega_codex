import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.ContinuityAndLevel
noncomputable section
namespace ArtinSoluble.R
open Polynomial IsLocalRing HeckeFamilyGluing
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Y : Family D} {I : Type}

namespace HeckeFamilyGluing

variable (Y) in
structure Pt where
  A : Type
  [commRing : CommRing A]
  [isLocalRing : IsLocalRing A]
  [isNoetherianRing : IsNoetherianRing A]
  φ : Y.𝕋 →+* A
  [isLocalHom : IsLocalHom φ]
  ρ : MatRep D.GK (ZMod p) A
  cont : ρ.Cont A
  frob : ∀ w f, GoodFrob D w f → (ρ f).charpolyRev = (Y.H w).map φ

attribute [instance] Pt.commRing Pt.isLocalRing Pt.isNoetherianRing Pt.isLocalHom

theorem Pt.exists_trace (s : I → Pt Y) {g : D.GK} (hg : eps p g = 1) : ∃ a, ∀ i, ((s i).ρ g).trace = (s i).φ a :=
  (Rigid.isClosed_exists (fun i => (s i).φ) (y := fun i g => ((s i).ρ g).trace)
    fun i => .sum _ fun k _ => (s i).cont k k).closure_subset <| mem_closure D (C := {g | ∃ a, ∀ i, ((s i).ρ g).trace = (s i).φ a}) (fun w φ h => ⟨-(Y.H w).coeff 1, fun i => by
      rw [map_neg, ← coeff_map, ← (s i).frob w φ h]; simp⟩) hg

theorem trace_invol {A ν : Type} [CommRing A] [IsDomain A] [CharZero A] [Fintype ν] [DecidableEq ν] {M : Matrix ν ν A}
    (h : M * M = 1) : ∃ n ≤ Fintype.card ν, M.trace = 2 * n - Fintype.card ν := by
  obtain ⟨κ, _, k, hk⟩ : ∃ (κ : Type) (_ : Field κ) (k : A →+* κ), Function.Injective k :=
    ⟨_, _, _, IsFractionRing.injective A (FractionRing A)⟩
  have : CharZero κ := (RingHom.charZero_iff hk).1 inferInstance
  obtain ⟨f, ff, tr⟩ : ∃ f : Module.End κ (ν → κ), f * f = 1 ∧ LinearMap.trace κ _ f = k M.trace :=
    ⟨Matrix.toLinAlgEquiv' (k.mapMatrix M), by rw [← map_mul, ← map_mul, h, map_one, map_one],
      (Matrix.trace_toLin'_eq _).trans (AddMonoidHom.map_trace k M).symm⟩
  have i : IsIdempotentElem ((2 : κ)⁻¹ • (1 + f)) := by
    rw [IsIdempotentElem, smul_mul_smul_comm, add_mul, one_mul, mul_add, mul_one, ff]; module
  have t := (LinearMap.IsIdempotentElem.isProj_range _ i).trace
  refine ⟨Module.finrank κ (LinearMap.range ((2 : κ)⁻¹ • (1 + f))), (Submodule.finrank_le _).trans (by simp), hk ?_⟩
  rw [map_sub, map_mul, map_natCast, map_natCast, map_ofNat, ← t, map_smul, map_add, tr]; simp

end HeckeFamilyGluing

theorem Hecke.exists_trace (hY : Hecke Y) (s : I → RepAt Y) (g : D.GK) (hg : D.cyclotomicCharacterK g = 1) :
    ∃ a, (Y.ind g).trace = Y.axis a ∧ ∀ i, ((s i).ρ g).trace = (s i).φ a := by
  have := hY.axis_local
  obtain ⟨a, h⟩ := Pt.exists_trace (Y := Y) (fun o : Option I => o.elim
    ⟨_, Y.axis, Y.ind, hY.cont_ind, fun w f k => (hY.H_axis w k.notMem f k.frob).symm⟩
    fun i => ⟨_, (s i).φ, (s i).ρ, (s i).isRep.cont, fun w f k => (s i).frob w (k.notMem ∘ .inr) k.good k.deep f k.frob⟩) hg
  exact ⟨a, h none, fun i => h (some i)⟩

theorem Hecke.exists_det (hY : Hecke Y) (h : ∀ a : Y.𝕋, a ≠ 0 → ∃ s : RepAt Y, s.φ a ≠ 0) :
    ∃ (ρ : Det D.GK (ZMod p) Y.𝕋) (I : Type) (s : I → RepAt Y), (∀ a, (∀ i, (s i).φ a = 0) → a = 0) ∧
      ∀ i, ρ.map (s i).φ = .of (s i).ρ := by
  choose s hs using fun a : {a : Y.𝕋 // a ≠ 0} => h a a.2
  choose! t t0 t1 using hY.exists_trace s
  obtain ⟨e, he, hΔ⟩ := irreducibleAt_ind (Y := Y) ⊤ D.cyclotomicCharacterK.ker (fun _ _ h => h) (exists_act D)
  let Δ := (Matrix.of fun i j => t (e i * e j)).det
  have key {A : Type} [CommRing A] (f : Y.𝕋 →+* A) (r : MatRep D.GK (ZMod p) A)
      (h : ∀ g, D.cyclotomicCharacterK g = 1 → (r g).trace = f (t g)) : ((Det.of r).gram e).det = f Δ := by
    rw [RingHom.map_det]
    exact congrArg _ (Matrix.ext fun i j => (Det.trace_of _ _).trans (h _ (mul_mem (he i) (he j))))
  have ne : Δ ≠ 0 := fun z => hΔ (by rw [key _ _ t0, z, map_zero]; exact zero_mem _)
  let I := {a // (s a).φ Δ ≠ 0}
  have inj (a) (k : ∀ i : I, (s i.1).φ a = 0) : a = 0 := by_contra fun ha => by
    have := mul_ne_zero_iff.1 ((map_mul _ _ _).symm.trans_ne (hs ⟨Δ * a, mul_ne_zero ne ha⟩))
    exact this.2 (k ⟨_, this.1⟩)
  obtain ⟨ρ, -, h⟩ := Rigid.glue (fun i : I => (s i.1).φ) inj (cyc D) (fun i => (s i.1).ρ) (fun i => (s i.1).isRep.cont)
    (fun i => (s i.1).trace_conjugate_eq_trace_inv) (fun g hg => subset_closure ⟨t g, fun i => t1 g hg _⟩) e he
    fun i => (key _ _ fun g hg => t1 g hg _).trans_ne i.2
  exact ⟨ρ, I, fun i => s i.1, inj, h⟩

theorem Hecke.hasRho (hY : Hecke Y) (hψ : residue Y.O (Y.ψ 0 D.σ) = 1) (h : ∀ a : Y.𝕋, a ≠ 0 → ∃ s : RepAt Y, s.φ a ≠ 0) : HasRho Y := by
  obtain ⟨ρ, I, s, inj, hs⟩ := hY.exists_det h
  have eq {a b} (h : ∀ i, (s i).φ a = (s i).φ b) : a = b := sub_eq_zero.1 (inj _ fun i => by rw [map_sub, h, sub_self])
  have peq {a b : Y.𝕋[X]} (h : ∀ i, a.map (s i).φ = b.map (s i).φ) : a = b :=
    Polynomial.ext fun k => eq fun i => by rw [← coeff_map, h, coeff_map]
  have hP (i g) : (ρ.poly g).map (s i).φ = ((s i).ρ g).charpolyRev := congrArg (·.poly g) (hs i)
  have h : IsRho Y ρ := by
    refine ⟨fun k => Rigid.isCont_of_forall (fun i => (s i).φ) inj fun i => ?_, fun g x hx => peq fun i => ?_,
      fun g => peq fun i => ?_, fun w hw hg hd φ hφ => peq fun i => (hP i φ).trans ((s i).frob w hw hg hd φ hφ)⟩
    · simp only [← coeff_map, hP]
      exact .charpolyRev_coeff (s i).isRep.cont k
    · rw [hP, hP, map_mul, eq_one_of_levelKer D (s i).isRep D.isGoodModulus_basePlaces.stable (s i).ρ_N x hx, mul_one]
    · rw [hP, hP]
      exact Newton.charpolyRev_eq fun k => by simp only [← map_pow, inv_pow, (s i).trace_conjugate_eq_trace_inv]
  have uniq (ρ') (h' : IsRho Y ρ') : ρ' = ρ :=
    Rigid.unique (cyc D) h.trace_conjugate_eq_trace_inv h'.trace_conjugate_eq_trace_inv (h.irreducibleAt_𝔓 hY ⊤ _ (fun _ _ h => h) (exists_act D))
      (eq_of_frob D h'.cont_trace h.cont_trace fun w φ k => by simp [Det.trace, h.goodFrob k, h'.goodFrob k])
  have hσ : ρ.trace D.σK = 1 := by
    obtain ⟨n, le, hn⟩ := Finset.prod_eq_zero_iff.1 <| inj (∏ n ∈ Finset.range (p + 1), (ρ.trace D.σK - ((2 * n - p : ℤ) : Y.𝕋)))
      fun i => by
        obtain ⟨n, le, e⟩ := trace_invol (M := (s i).ρ D.σK) (by rw [← map_mul]; exact (s i).ρ_N _ D.σ_sq)
        rw [ZMod.card] at le e
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_range_succ_iff.2 le) (by
          rw [map_sub, map_intCast, ← Det.trace_map, hs, Det.trace_of, e]; simp)
    generalize hm : (2 * n - p : ℤ) = m at hn
    rw [sub_eq_zero] at hn
    have h4 (j : ZMod p) : j = -j ↔ j = 0 :=
      eq_comm.trans (Ring.eq_self_iff_eq_zero_of_char_ne_two (by rw [ZMod.ringChar_zmod_n]; exact D.p_ne_two))
    have e := congrArg Y.origin hn
    rw [← Det.trace_map, h.map_origin hY, Det.trace_of, map_intCast] at e
    change ∑ j, (if j = D.act D.σ j then (Y.ψ j D.σ : Y.O) else 0) = _ at e
    replace e : (Y.ψ 0 D.σ : Y.O) = m := by simpa [h4] using e
    obtain ⟨k, hk⟩ := (CharP.intCast_eq_zero_iff (ResidueField Y.O) p (m - 1)).1 (by simpa [e, sub_eq_zero] using hψ)
    obtain rfl : m = 1 := by
      have := Finset.mem_range.1 le
      have := D.seven_le
      have : -2 < k := by nlinarith
      have : k < 1 := by nlinarith
      interval_cases k <;> omega
    simpa using hn
  refine ⟨⟨ρ, h, uniq⟩, fun _ h => h.familyAxisAndDeterminant_holds hY, fun _ k => uniq _ k ▸ ?_, fun _ k => uniq _ k ▸ h.artinianLocalPoints_of_trace_eq_one hY hσ,
    fun _ k => uniq _ k ▸ h.irreducibleAndUnique_of_trace_eq_one hY hσ⟩
  intro w hw τ φ hq
  refine ⟨peq fun i => (hP i φ).trans ((s i).patching w hw τ φ hq).1, fun e e1 e2 => ?_⟩
  have key {R : Type} [CommRing R] {f : Y.𝕋 →+* R} {r : MatRep D.GK (ZMod p) R} (hr : ρ.map f = .of r) (g δ) :
      f (ρ.trace g + (δ - 1) * e.sum fun k a => a * ρ.trace (g * φ ^ k)) =
        (r g * (1 + (f δ - 1) • aeval (r φ) (e.map f))).trace := by
    rw [aeval_def, eval₂_map, eval₂_eq_sum]
    simp only [RingHom.comp_apply, ← Algebra.smul_def]
    simp [Polynomial.sum, ← Det.trace_map, hr, mul_add, Finset.mul_sum]
  have H (g) : ρ.trace (g * τ) = ρ.trace g + (Y.δ ⟨w, τ, φ⟩ - 1) * e.sum fun k a => a * ρ.trace (g * φ ^ k) := eq fun i => by
    rw [key (hs i), ← Det.trace_map, hs, Det.trace_of, map_mul, ((s i).patching w hw τ φ hq).2 e e1 e2]
  refine ⟨H, fun R _ f r hr hi => Det.Irreducible.ext (hr ▸ hi) fun g => ?_⟩
  rw [← key hr, ← H, ← Det.trace_map, hr, Det.trace_of, map_mul]

end ArtinSoluble.R
