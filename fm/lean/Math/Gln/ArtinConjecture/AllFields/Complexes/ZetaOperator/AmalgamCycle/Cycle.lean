import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamCycle.SlantProduct
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.TateEquivalence
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.AmalgamCycle
open Ch ArtinAllFields.Cx AmalgamFibre Shuffle
open ArtinSoluble.Z.K (map_cob cob_map cob_smul cob_congr cob_mem cob_sub cob_cob cob_cons)
attribute [-simp] Subgroup.coe_subtype
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {a : GA K n × GA K 1} {T : Set (Fin (n + 1))} {χ : (Af K)ˣ →* (Cyc R q)ˣ} {κ : X.KroneckerData R} {κ' : X.KroneckerData (Cyc R q)} {i : ℤ}

structure Fam (i : ℤ) (F : List (SubspaceFlagVertex K n) → Fix R q (cover X S χ a T).Ch) : Prop where
  nil : F [] = 0
  deg : ∀ s, F s ∈ DifferentialGrading.X (s.length - 1 + i)
  mem : ∀ s k, F s k ∈ car χ T _ s
  eqv : ∀ (g : autGrp X S a) s k, F (s.map (g.1.1.m.1 • ·)) k = Sys.deck _ _ g.1 (F s k)

variable (lev : IsLev p S)
include lev

theorem sec_fam {e} (h : IsSec S χ a T κ' e) {ω : Fix R q (unitSys X S χ).Ch} (m : ω ∈ DifferentialGrading.X i) : Fam ((deg K * n : ℕ) + i) (fam e ω) :=
  have u := sec_uInv lev h
  ⟨ext fun k => smul_eq_zero_of_right _ (u.sl_mem (P := ⊥) (by simp [h.nil]) _), u.fam_deg (valid_cov lev).isDifferentialGraded₂ h.degree m,
    fun s k => zsmul_mem (u.sl_mem (fun r l => carrier_mono₂ l (by rw [car, List.map_map]; exact h.mem r)) _) _, fun g s k => by
      rw [fam, fam, List.length_map, map_zsmul, u.map_sl u _ (g.1.1.m.1 • ·) fun r => by rw [← h.eqv]; simp [show g.1.1.m.2 = 1 from g.2.2]; rfl]⟩

theorem Fam.univ {F : _ → Fix R q (cover X S χ a T).Ch} (h : Fam i F) : Fam i fun s => Fix.map (inc _ (cover X S χ a .univ)) (F s) :=
  ⟨by simp [h.nil], fun s => by simpa using (isHom_map (isMap_inc.isHom (valid_cov lev) (valid_cov lev))).deg (h.deg s),
    fun s k => map_mem_of_mem_car _ (h.mem s k) fun t u φ m => Submodule.subset_span ⟨t, φ, u, (inc_of m).symm⟩, by simp only [map_at, h.eqv, inc_deck lev, implies_true]⟩

theorem exists_proj {e} (h : IsSec S χ a T κ' e) (v s) : ∃ P : Module.End (Cyc R q) (cover X S χ a .univ).Ch, IsHom 0 P ∧
    LinearMap.IsProj (car χ .univ _ (v :: s) ⊓ LinearMap.ker (toUnits S χ a .univ κ')) P := by
  obtain ⟨ρ, hom, im, fix, k⟩ := exists_retr κ' χ .univ lev (le_refl (fibGrp X S a)) v s
  have I := (isMap_inc (X := X) (χ := χ) (a := a) (T := T)).isHom (valid_cov lev) (valid_cov lev)
  have D := (valid_cov (χ := χ) (T := .univ) (Δ := fibGrp X S a) lev).isDifferentialGraded₂
  have u := (sec_uInv lev h).post (inc _ (cover X S χ a .univ))
  have G := (uInv_gen (X := X) (χ := χ)).toInv (a := a) lev
  obtain ⟨σ, hσ, sec⟩ : ∃ σ : (unitSys X S χ).Ch →ₗ[Cyc R q] (cover X S χ a .univ).Ch, IsHom (deg K * n : ℕ) σ ∧ ∀ w, toUnits S χ a _ κ' (σ w) = w := by
    refine ⟨sl (fun r => inc _ _ (e r)) [v], ⟨fun j _ => Sys.mem_of_deg _ fun t c _ l => ?_, fun w => ?_⟩, fun w => ?_⟩
    · rw [u.sl_of]; exact D.smul_mem _ (ez_mem_of_forall_mem fun r _ z _ _ => by convert I.deg (h.degree r) using 2; rw [List.length_singleton] at z; omega)
    · rw [u.d_sl D fun r => by rw [I.comm, h.closed, map_cob]]
      simpa [cob_cons] using u.sl_mem (P := ⊥) (s := []) (by simp [h.nil]) w
    · simp only [u.post_sl, sec_univ lev h]; exact sl_gen v w
  have Q : IsHom 0 fun x => σ (toUnits S χ a .univ κ' x) := by
    simp only [toUnits_eq, G.map_C lev]
    refine ⟨(G.post σ).C_deg lev D fun r => hσ.deg (Sys.of_mem (by simp)), fun x => ?_⟩
    rw [(G.post σ).C_d lev]
    refine ((G.post σ).map_C lev (Sys.D _) x).trans ?_
    congr 2; ext1 r
    exact (hσ.comm _).trans (by rw [gen, valid_units.d_of (by trivial), map_cob, cob_map]; rfl)
  refine ⟨ρ ∘ₗ (LinearMap.id - σ ∘ₗ toUnits S χ a .univ κ'), by exact hom.comp (IsHom.id.sub Q), fun x => ⟨im _, ?_⟩, fun x m => by simp [LinearMap.mem_ker.1 m.2, fix x m.1]⟩
  have z y : toUnits S χ a .univ κ' (ρ y) = toUnits S χ a .univ κ' y := by rw [toUnits_eq, k G]; simp only [gen, List.map_map]; rfl
  simp [z, sec]

theorem exists_cycle (ch : (p : R) = 0) {τ : Chr q K} (hτ : IsRetr p S τ) (pos : n ≠ 0) (up : IsUp κ κ')
    {e : ∀ b, _ → (cover X S (univ R τ) a {endPos n b}).Ch} (h : ∀ b, IsSec S _ a _ κ' (e b)) {ω : Fix R q (unitSys X S (univ R τ)).Ch} (m : ω ∈ DifferentialGrading.X i) (c : d ω = 0) :
    ∃ (x : _ → (cover X S (univ R τ) a .univ).Ch) (w : _ → Fix R q (cover X S (univ R τ) a .univ).Ch),
      Fam ((deg K * n : ℕ) + i) (fun s => .of (x s)) ∧ Fam ((deg K * n : ℕ) + i + 1) w ∧ (∀ s, toUnits S _ a _ κ' (x s) = 0) ∧
      (∀ s, per R q 1 • (d (x s) - cob x s) = 0) ∧
      ∀ s, Fix.map (inc _ _) (fam (e true) ω s) - Fix.map (inc _ _) (fam (e false) ω s) - cob w s = Fix.of (per R q 1 • x s) + d (w s) := by
  have ta {i y} := tate lev ch a hτ pos up (i := i) (y := y)
  generalize univ R τ = χ at *
  obtain ⟨ρ, hρ⟩ := exists_deck χ .univ (fibGrp X S a) lev
  have f b := (sec_fam lev (h b) m).univ lev
  let F s : Fix R q (cover X S χ a .univ).Ch := Fix.map (inc _ _) (fam (e true) ω s) - Fix.map (inc _ _) (fam (e false) ω s)
  have U b s k : toUnits S χ a .univ κ' (inc _ _ (fam (e b) ω s k)) = fam (gen X S χ) ω s k := by
    simp only [fam, map_zsmul, (sec_uInv lev (h b)).post_sl, ((sec_uInv lev (h b)).post _).post_sl, sec_univ lev (h b)]
  have cl s : d (F s) = cob F s := by
    simp only [F, map_sub, cob_sub, fun T => (isHom_map ((isMap_inc (X := X) (χ := χ) (a := a) (T := T)).isHom (valid_cov lev) (valid_cov lev))).comm,
      fun b => (sec_uInv lev (h b)).d_fam (valid_cov lev).isDifferentialGraded₂ (h b).closed c, map_cob]
  have hF : IsFam (fun g : autGrp X S a => (g.1.1.m.1 • ·)) (ρ.comp (Subgroup.subtype _)) (car χ .univ _ · ⊓ LinearMap.ker (toUnits S χ a .univ κ')) _ F :=
    ⟨sub_eq_zero.2 ((f _).nil.trans (f _).nil.symm), fun s => sub_mem ((f _).deg s) ((f _).deg s),
      fun s k => ⟨sub_mem ((f _).mem s k) ((f _).mem s k), by simp [F, U]⟩, fun g s => ext fun k =>
        (congrArg₂ (· - ·) ((f _).eqv g s k) ((f _).eqv g s k)).trans (by rw [← (hρ _).1]; exact (map_sub _ _ _).symm)⟩
  obtain ⟨x, w, hx, hw, eq⟩ := hF.exists_norm ⟨by simp, by simp [mul_smul], fun g v k =>
      Subtype.ext (Subtype.ext (Aff.ext g.2.1 (Prod.ext (mul_eq_right.1 (congrArg (·.g) k)) g.2.2)))⟩ cl (fun g => (hρ g).2)
    (fun _ _ l => inf_le_inf_right _ (carrier_mono₂ l)) (fun g s x k => by
      change ρ g x ∈ _
      have G := (uInv_gen (X := X) (χ := χ)).toInv (a := a) lev
      have z : (fun t : List (CoveringVertex n K) => (χ (toH S g.1.1.m.2) : Cyc R q) • gen X S χ (t.map (mvL g.1.1.m))) = gen X S χ := by
        ext1; simp [gen, mvL, Function.comp_def, show g.1.1.m.2 = 1 from g.2.2]
      rw [(hρ _).1, Submodule.mem_inf, LinearMap.mem_ker, toUnits_eq, G.C_deck lev g (by rwa [z]), z, ← toUnits_eq]
      exact ⟨deck_mem_car_map_smul lev _ k.1, k.2⟩) (by
      rintro (_ | ⟨v, s⟩) ne j y dg mem cy; exact (ne rfl).elim
      obtain ⟨P, hom, hP⟩ := exists_proj lev (h true) v s
      obtain ⟨x, hx, w, hw, k⟩ := ta dg (fun k => (mem k).2) cy
      refine ⟨P x, by simpa using hom.deg hx, Fix.map P w, by simpa using (isHom_map hom).deg hw, hP.1 _, fun _ => hP.1 _, ?_⟩
      rw [(isHom_map hom).comm, ← map_smul, ← map_of, ← map_add, ← k]; exact ext fun k => (hP.2 _ (mem k)).symm)
  refine ⟨x, w, ⟨hx.nil, hx.deg, fun s k => (hx.mem s k).1, fun g s k => by rw [← (hρ _).1]; exact congrFun (hx.eqv g s) k⟩,
    ⟨hw.nil, hw.deg, fun s k => (hw.mem s k).1, fun g s k => by rw [← (hρ _).1]; exact congrFun (hw.eqv g s) k⟩, fun s => (hx.mem s 0).2, fun s => ?_, eq⟩
  have D := (valid_cov (χ := χ) (T := .univ) (Δ := fibGrp X S a) lev).isDifferentialGraded₂
  have z s : per R q 1 • x s = F s 0 - cob (w · 0) s - d (w s 0) := by rw [← cob_at, ← sub_at, eq]; simp [d_zero, Fix.of]
  rw [smul_sub, ← D.d_smul, ← cob_smul]
  simp only [z, map_sub, cob_sub, cob_cob, D.dd, map_cob]
  rw [← d_zero, cl, cob_at]; simp

end ArtinAllFields.Zeta.AmalgamCycle
