import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Paths.LocalCharacters
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Paths.ChangeOfFrame
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.CoreRegularity
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus.LocusPaths
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O B R : Type} [CommRing O] [IsScal p O] [CommRing B] [CommRing R]
  {j : Fin n} {a b : Fin (n + 1)} {v : WildPrime F}

structure Coords (ϖ w y : B) : Prop where
  one : ∀ c, IsRegularLocalRing (B ⧸ Ideal.span {ϖ + w * c})
  l : IsRegularLocalRing (B ⧸ Ideal.span {ϖ, w})
  m : IsRegularLocalRing (B ⧸ Ideal.span {ϖ, y})
  yl : y ∉ Ideal.span {ϖ, w}
  wm : w ∉ Ideal.span {ϖ, y}

theorem prime_of_reg {I : Ideal B} (h : IsRegularLocalRing (B ⧸ I)) : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 (RegularLocalRings.isDomain _)
include p in
theorem scal_mem [Algebra O B] {ϖ o : O} (i : Irreducible ϖ) {I : Ideal B} (m : algebraMap O B ϖ ∈ I) (h : ¬ IsUnit o) :
    algebraMap O B o ∈ I := I.mem_of_dvd (map_dvd _ (Ideal.mem_span_singleton.1 (i.maximalIdeal_eq.le h))) m

section
open MvPowerSeries
variable {ι : Type} [Finite ι] {ϖ : O}
theorem dvd_der {r : MvPowerSeries ι O} {i k : ι} (h : r ∈ Ideal.span {C ϖ, X k}) (ne : k ≠ i) : ϖ ∣ constantCoeff (CompatibilityTheory.MvPowerSeries.pderiv O i r) := by
  obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.1 h
  simp [pderiv_X, ne, ne.symm]

include p
theorem coords_X (ir : Irreducible ϖ) {i k : ι} (ne : i ≠ k) : Coords (C ϖ) (X i) (X k) := by
  have mem (r : MvPowerSeries ι O) : r ∈ maximalIdeal _ ↔ ϖ ∣ constantCoeff r := by
    rw [← Ideal.mem_span_singleton, ← ir.maximalIdeal_eq]; exact isUnit_iff_constantCoeff.not
  have sq {r} (h : r ∈ maximalIdeal (MvPowerSeries ι O) ^ 2) : ϖ * ϖ ∣ constantCoeff r ∧ ∀ i, ϖ ∣ constantCoeff (CompatibilityTheory.MvPowerSeries.pderiv O i r) := by
    rw [pow_two] at h
    refine Submodule.mul_induction_on h (fun x a y b => ?_) fun x y a b => ?_ <;> simp only [map_add, map_mul, Derivation.leibniz, smul_eq_mul]
    · rw [mem] at a b; exact ⟨mul_dvd_mul a b, fun _ => (a.mul_right _).add (b.mul_right _)⟩
    · exact ⟨a.1.add b.1, fun i => (a.2 i).add (b.2 i)⟩
  have two (i : ι) : IsRegularLocalRing (MvPowerSeries ι O ⧸ Ideal.span {C ϖ, X i}) := by
    rw [← Matrix.range_cons_cons_empty (C ϖ) (X i) ![]]
    refine RegularLocalRings.Indep.quotient ⟨?_, fun c h => ?_⟩ <;> simp only [Fin.forall_fin_two, mem]
    · simp
    · exact ⟨by simpa [mul_dvd_mul_iff_right ir.ne_zero] using (sq h).1, by simpa [dvd_add_right (dvd_mul_right ϖ _)] using (sq h).2 i⟩
  refine ⟨fun c => ?_, two i, two k, fun h => ir.not_dvd_one (by simpa using dvd_der h ne), fun h => ir.not_dvd_one (by simpa using dvd_der h ne.symm)⟩
  rw [← Set.range_const (ι := Unit) (c := C ϖ + X i * c)]
  exact RegularLocalRings.Indep.quotient ⟨fun _ => (mem _).2 (by simp), fun c h _ => (mem _).2 (by simpa [mul_dvd_mul_iff_right ir.ne_zero] using (sq h).1)⟩

theorem ps_ev [Algebra O R] [IsLocalRing R] [AnalyticLocalRing O R] (x : ι → R) (m : ∀ i, x i ∈ maximalIdeal R) :
    ∃ ψ : MvPowerSeries ι O →ₐ[O] R, IsLocalHom ψ ∧ ∀ i, ψ (X i) = x i := by
  obtain ⟨f, hf⟩ := AnalyticLocalRing.ex (O := O) x m
  obtain ⟨e, he⟩ := Ser.exists_equiv (O := O) (σ := ι)
  have := (Ser.isLocalHom_iff f).2 fun i => hf i ▸ m i
  exact ⟨f.comp e.symm, ⟨fun r u => by simpa using (this.1 _ u).map e⟩, by simpa [← he]⟩

theorem ps_onto {σ : Type} (f : Ser O σ →ₐ[O] MvPowerSeries ι O) (h : ∀ i, ∃ r, f r = X i) : Surjective f := by
  choose x e using h
  have m (i : ι) : X i ∈ maximalIdeal (MvPowerSeries ι O) := by simp [isUnit_iff_constantCoeff]
  obtain ⟨g, -, hg⟩ := ps_ev (O := O) x fun i u => m i (e i ▸ u.map f)
  exact fun r => ⟨g r, (AlgHom.congr_fun (SerAux.alg_ext _ (F := AlgHom.id O (MvPowerSeries ι O)) (G := f.comp g) m (by simp [hg, e])) r).symm⟩
end

structure Form (P : RankInduction₂.Loc F n B) (v : WildPrime F) (a b : Fin (n + 1)) (ϖ w y : B) (χ : ∀ u : WildPrime F, Dec u.1 → Fin (n + 1) → B) (s : ∀ u : WildPrime F, Dec u.1 → B) : Prop where
  t : P.t = fun _ => ϖ * w
  δ : ∀ u g i, P.δ u g i = χ u g i + if b = i then y ^ 2 * (ϖ + w * y) * s u g else 0
  c : ∀ u g, (P.c u g).y = mat a b ϖ w y (χ u g) (s u g)
  tors : ∀ (u : WildPrime F) (g : Dec u.1), ↑g ∈ Tors u.1 → P.c u g = 1
  off : ∀ u ≠ v, ∀ g, s u g = 0
  eq : ∀ g, χ v g a = χ v g b
  one : ∃ g : Dec v.1, F.ε g = 1 ∧ s v g = χ v g a ∧ IsUnit (s v g)
  nat : ∀ g, ∃ ν : ZMod p, s v g - χ v g b * ν.val ∈ Ideal.span {ϖ, w}
  w_eq : P.w = w

theorem exists_form [IsCNL B] [IsDomain B] (hp : (p : B) ∈ maximalIdeal B) (ad : Adj j a b) (bs : ∀ u : WildPrime F, LocBasis u.1) (pos : 0 < v.1.place.locDeg F.G)
    {ϖ w y : B} (pl : (p : B) ∈ Ideal.span {ϖ, w}) (t0 : ϖ * w ≠ 0) (τ0 : y ^ 2 * (ϖ + w * y) ≠ 0) (wm : w ∈ maximalIdeal B) (ym : y ∈ maximalIdeal B)
    (χ : ∀ u : WildPrime F, Dec u.1 → Fin (n + 1) → B) (ch : ∀ u i, RankInduction₂.IsChar (χ u · i)) (res : ∀ u g i, residue B (χ u g i) = 1) (eq : ∀ g, χ v g a = χ v g b)
    (x : ∀ u : WildPrime F, Fin (u.1.place.locDeg F.G + 1) → Fin n → B) :
    ∃ P s, RankInduction₂.IsLoc P ∧ Form P v a b ϖ w y χ s ∧ ∀ u m i, (P.c u ((bs u).g m)).e i = x u m i := by
  obtain ⟨σ, c, z, o, add⟩ := exists_bin hp (Ideal.mul_mem_right (ϖ + w * y) _ (Ideal.pow_mem_of_mem _ ym 2 two_pos))
  replace c : IsCont B σ := .of_injective (LinearMap.mulLeft B _) (mul_right_injective₀ τ0) c
  replace z := (mul_eq_zero.1 z).resolve_left τ0
  replace o := (mul_eq_left₀ τ0).1 o
  replace add (a b) := mul_left_cancel₀ τ0 (add a b)
  obtain ⟨s, hs⟩ : ∃ s : ∀ u : WildPrime F, Dec u.1 → B, ∀ u g, s u g = if u = v then χ u g b * σ ((bs u).l (.last _) g).toAdd else 0 := ⟨_, fun _ _ => rfl⟩
  have χm (u g h i) : χ u (g * h) i = χ u g i * χ u h i := (ch u i).mul g h
  have mul (u g h) : s u (g * h) = χ u g b * s u h + s u g * χ u h b + y ^ 2 * (ϖ + w * y) * s u g * s u h := by
    simp only [hs, map_mul, toAdd_mul, add, χm]; split_ifs <;> ring
  have cont (u) : IsCont B fun g => s u g := by
    simp only [hs]; split_ifs; exacts [(ch u b).cont.mul (c.comp (continuous_toAdd.comp ((bs u).l _).continuous)), .const 0]
  have tors (u : WildPrime F) (g : Dec u.1) (t : ↑g ∈ Tors u.1) : s u g = 0 ∧ χ u g = 1 := ⟨by simp [hs, Pres.hom_tors _ t, z], funext fun i => (ch u i).tors g t⟩
  choose C hom cy ct ce using fun u => exists_comp hp (bs u) (t := fun _ => ϖ * w) (fun _ => t0) (fun _ => Ideal.mul_mem_left _ _ wm)
    (fun g => mat a b ϖ w y (χ u g) (s u g)) (fun g h => by
      rw [ad.mat_mul, mul, funext (χm u g h)]
      rcases eq_or_ne u v with rfl | ne
      exacts [.inr ⟨eq g, eq h⟩, .inl (by simp [hs, ne])])
    (fun i k => .add (by simp only [Matrix.diagonal_apply]; split_ifs; exacts [(ch u i).cont, .const 0]) ((cont u).mul (.const _)))
    (fun g t => by simp [mat, tors u g t]) (fun g => by simp only [map_mat, res, (residue_eq_zero_iff _).2 ym, mat_zero, Matrix.diagonal_one]) (x u)
  have one : s v ((bs v).g (.last _)) = χ v ((bs v).g (.last _)) a := by simp [hs, (bs v).dual, o, eq]
  refine ⟨⟨⟨w, fun u g i => χ u g i + if b = i then y ^ 2 * (ϖ + w * y) * s u g else 0⟩, _, C⟩, s, ⟨fun u i => ?_, hom, fun u g t => by simp [ct u g t]⟩,
    ⟨rfl, fun _ _ _ => rfl, cy, ct, fun u ne => by simp [hs, ne], eq, ⟨_, (bs v).eps _ (Fin.ne_of_val_ne pos.ne'), one, ?_⟩, fun g => ?_, rfl⟩, ce⟩
  · dsimp only
    split_ifs with e
    · subst e; exact ⟨fun g h => by rw [mul, χm]; ring, (ch u b).cont.add (.mul (.const _) (cont u)), fun g t => by simp [tors u g t]⟩
    · simpa using ch u i
  · rw [← residue_ne_zero_iff_isUnit, one, res]; exact one_ne_zero
  rw [hs, if_pos rfl]
  generalize ((bs v).l (.last _) g).toAdd = r
  obtain ⟨f, hf⟩ : ∃ f : ℤ_[p] →+ B ⧸ Ideal.span {ϖ, w}, ∀ r, Ideal.Quotient.mk _ (σ r) = f r := ⟨.mk' (fun r => Ideal.Quotient.mk _ (σ r)) fun r r' =>
    Ideal.Quotient.eq.2 (Ideal.mem_span_pair.2 ⟨y ^ 2 * σ r * σ r', y ^ 3 * σ r * σ r', by simp only [add]; ring⟩), fun _ => rfl⟩
  obtain ⟨k, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p.le r.toZMod_spec)
  refine ⟨r.toZMod, ?_⟩
  rw [ZMod.cast_eq_val, ← nsmul_eq_mul, ← nsmul_one] at e
  replace e := congrArg f e
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast] at pl
  rw [map_sub, map_nsmul, map_nsmul, nsmul_eq_mul p, pl, zero_mul, sub_eq_zero, ← hf, ← hf, o, map_one, nsmul_one] at e
  rw [← Ideal.Quotient.eq, map_mul, map_mul, e, map_natCast]

variable [Algebra O B] [Algebra O R]

theorem exists_wt [IsCNL B] {𝔩 : Ideal B} (q : 𝔩.IsPrime) (pl : (p : B) ∈ 𝔩) {y} (yl : y ∉ 𝔩) (ym : y ∈ maximalIdeal B) (ψ : B →ₐ[O] R) (p0 : (p : R) = 0) (y0 : ψ y = 0)
    (u : F.Prime) (h : Fin (n + 1) → ℤ) : ∃ χ : Fin (n + 1) → Dec u → B, (∀ i, RankInduction₂.IsChar (χ i)) ∧ (∀ i g, ψ (χ i g) = 1) ∧
      (∀ i k, (∀ g, χ i g - χ k g ∈ 𝔩) → i = k) ∧ ∀ (i) (g : Dec u), g.1.1 ∈ u.place.I → χ i g = epow O g.1 (h i) := by
  have hp := le_maximalIdeal q.ne_top pl
  obtain ⟨ν, a, b⟩ := FlaggedLoci.exists_unram u
  choose θ ch z o s hs using fun i : Fin (n + 1) => exists_pow hp (Ideal.pow_mem_of_mem _ ym (i + 1) i.1.succ_pos) ν
  refine ⟨fun i g => epow O g.1 (h i) * θ i g, fun i => char_mul (char_epow hp _) (ch i), fun i g => by simp [hs, y0, RankInduction₂.Rep.epow_eq_one F O p0],
    fun i k e => ?_, fun i g m => by simp [z i g (a g m)]⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem] at pl yl
  replace e : Ideal.Quotient.mkₐ O 𝔩 _ = Ideal.Quotient.mkₐ O 𝔩 _ := Ideal.Quotient.eq.2 (e ⟨_, frob_mem u⟩)
  simp only [o _ _ b, map_mul, FlaggedLoci.map_epow, RankInduction₂.Rep.epow_eq_one F O (B := B ⧸ 𝔩) pl, one_mul, map_add, add_right_inj, map_pow] at e
  exact Fin.ext (Nat.succ_injective (pow_injective_of_not_isUnit (fun u => ym ((FlaggedLoci.local_mk (O := O) 𝔩).1 _ u)) yl e))

variable (O B) in
structure Model (W : WildPrime F → ℕ → Option ℤ) (v : WildPrime F) (a b : Fin (n + 1)) (𝔮 : Ideal (𝕃 O F n)) where
  f : 𝕃 O F n →ₐ[O] B
  ϖ : O
  (w y : B)
  χ : ∀ u : WildPrime F, Dec u.1 → Fin (n + 1) → B
  s : ∀ u : WildPrime F, Dec u.1 → B
  irr : Irreducible ϖ
  co : Coords (algebraMap O B ϖ) w y
  form : Form ((uL O F n).map f) v a b (algebraMap O B ϖ) w y χ s
  loc : locs O F n ≤ RingHom.ker f
  onto : Surjective f
  le : (Ideal.span {algebraMap O B ϖ, w, y}).comap f ≤ 𝔮
  sep : ∀ u i k, i ≠ k → (∀ g, χ u g i - χ u g k ∈ Ideal.span {algebraMap O B ϖ, w}) → u = v ∧ (i = a ∧ k = b ∨ i = b ∧ k = a)
  wt : ∀ (u : WildPrime F) (g : Dec u.1) (i : Fin (n + 1)) h, W u i = some h → g.1.1 ∈ u.1.place.I → χ u g i = epow O g.1 h

abbrev Var (n : ℕ) (V : Set (WildPrime F)) : Type :=
  Bool ⊕ (Σ u : WildPrime F, Fin (u.1.place.locDeg F.G + 1) × Fin n) ⊕ Σ u : {u // u ∉ V}, Fin (u.1.1.place.locDeg F.G + 1) × Fin (n + 1)

open MvPowerSeries in
theorem exists_model [IsCNL R] (ad : Adj j a b) (f1 : F.F1) (pos : 0 < v.1.place.locDeg F.G) {V : Set (WildPrime F)} (hv : v ∈ V) {W : WildPrime F → ℕ → Option ℤ}
    (hW : ∀ u ∉ V, ∀ i, W u i = none) (free : W v a = none ∨ W v b = none) (θ : 𝕃 O F n →ₐ[O] R) [IsLocalHom θ] (l : (FlaggedLoci.𝔡 F).loc O n ≤ RingHom.ker θ)
    (tr : ∀ u ∈ V, ∀ g i, θ ((uL O F n).δ u g i) = 1) : Nonempty (Model O (MvPowerSeries (Var n V) O) W v a b (RingHom.ker θ)) := by
  have bs (u : WildPrime F) : LocBasis u.1 := (nonempty_locBasis f1 u.2).some
  obtain ⟨ϖ, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom θ
  have : IsCNL (MvPowerSeries (Var n V) O) := {}
  have : IsLocalHom (algebraMap O (MvPowerSeries (Var n V) O)) := ⟨fun _ u => u.map constantCoeff⟩
  have := RegularLocalRings.isDomain (MvPowerSeries (Var n V) O)
  have θm (c) : ((uL O F n).map θ).co c ∈ maximalIdeal R := by rw [FlaggedLoci.co_map]; exact (Ser.isLocalHom_iff θ).1 ‹_› c
  have Xm (i) : X i ∈ maximalIdeal (MvPowerSeries (Var n V) O) := by simp [isUnit_iff_constantCoeff]
  obtain ⟨ψ, loc, hψ⟩ := ps_ev (O := O) (ι := Var n V) (Sum.elim 0 <| Sum.elim (fun x => θ (((uL O F n).c x.1 ((bs _).g x.2.1)).e x.2.2))
    fun x => θ ((uL O F n).δ x.1 ((bs _).g x.2.1) x.2.2) - 1) (by rintro (_ | _ | _); exacts [zero_mem _, θm (.c _ _ (.e _)), θm (.par (.δ _ _ _))])
  have : IsLocalHom ψ.toRingHom := ⟨loc.1⟩
  have co := coords_X (ι := Var n V) ir (i := .inl false) (k := .inl true) (by simp)
  have pl : (p : MvPowerSeries (Var n V) O) ∈ Ideal.span {C ϖ, X (.inl false)} := by
    rw [← map_natCast (algebraMap O _)]; exact scal_mem ir (Ideal.subset_span (.inl (by rw [c_eq_algebraMap]))) (IsScal.p_mem (O := O))
  have hp := le_maximalIdeal (prime_of_reg co.l).ne_top pl
  have ex (u : WildPrime F) : ∃ χ : Fin (n + 1) → Dec u.1 → MvPowerSeries (Var n V) O, (∀ i, RankInduction₂.IsChar (χ i)) ∧ (∀ i g, ψ (χ i g) = θ ((uL O F n).δ u g i)) ∧
      (∀ i k, (∀ g, χ i g - χ k g ∈ Ideal.span {C ϖ, X (.inl false)}) → i = k) ∧
      (∀ (i : Fin (n + 1)) (g : Dec u.1) h, W u i = some h → g.1.1 ∈ u.1.place.I → χ i g = epow O g.1 h) ∧
      ∀ (h : u ∉ V) i m, χ i ((bs u).g m) = 1 + X (.inr (.inr ⟨⟨u, h⟩, m, i⟩)) := by
    by_cases h : u ∈ V
    · obtain ⟨χ, a, b, c, d⟩ := exists_wt (n := n) (prime_of_reg co.l) pl co.yl (Xm _) ψ (by simpa using FlaggedLoci.eqn l (.modp (p : O) trivial (IsScal.p_mem (O := O))))
        (hψ _) u.1 fun i => (W u i).getD 0
      exact ⟨χ, a, by simpa only [tr u h], c, fun i g _ e m => by rw [d i g m, e]; rfl, fun k => (k h).elim⟩
    choose χ ch val using fun i => exists_chr hp (bs u) (fun m => X (.inr (.inr ⟨⟨u, h⟩, m, i⟩))) fun _ => Xm _
    refine ⟨χ, ch, fun i => ?_, fun i k e => by_contra fun ne => ir.not_dvd_one ?_, by simp [hW u h], fun _ => val⟩
    · have c := RankInduction₂.Rep.char_map ψ.toRingHom (ch i)
      exact chr_ext (bs u) (.id R) c.cont c.mul c.tors ((FlaggedLoci.isLoc l).chr u i) (by simp [val, hψ])
    · simpa [val, pderiv_X, ne, Ne.symm ne] using dvd_der (e ((bs u).g 0)) (i := .inr (.inr ⟨⟨u, h⟩, 0, i⟩)) (by simp)
  choose χ ch ψχ sep wt val using ex
  obtain ⟨r, r1, r2, r3, r4⟩ : ∃ r : WildPrime F → Fin (n + 1) → Fin (n + 1), r v a = r v b ∧ (∀ u ∉ V, ∀ i, r u i = i) ∧ (∀ u (i : Fin (n + 1)) h, W u i = some h → r u i = i) ∧
      ∀ u i k, i ≠ k → r u i = r u k → u = v ∧ (i = a ∧ k = b ∨ i = b ∧ k = a) := by
    clear * - free hv
    rcases free with e | e
    exacts [⟨fun u i => if u = v ∧ i = a then b else i, by grind⟩, ⟨fun u i => if u = v ∧ i = b then a else i, by grind⟩]
  replace ψχ (u g i) : ψ (χ u (r u i) g) = θ ((uL O F n).δ u g i) := by
    by_cases h : u ∈ V
    · rw [ψχ, tr u h, tr u h]
    · rw [r2 u h, ψχ]
  obtain ⟨P, s, hP, fo, ce⟩ := exists_form hp ad bs pos pl (mul_ne_zero (fun e => ir.ne_zero (congrArg constantCoeff e)) fun e => co.wm (e ▸ zero_mem _))
    (mul_ne_zero (pow_ne_zero _ fun e => co.yl (by rw [e]; exact zero_mem _)) fun e => ir.ne_zero (by simpa using congrArg constantCoeff e)) (Xm _) (Xm (.inl true))
    (fun u g i => χ u (r u i) g) (fun _ _ => ch _ _) (fun u g i => Ideal.Quotient.eq.2 fun k => θm (.par (.δ u g i)) (by
      have := k.map ψ; rwa [map_sub, map_one, ψχ] at this)) (fun g => by rw [r1]) fun u m i => X (.inr (.inl ⟨u, m, i⟩))
  have ψt : ψ.toRingHom ∘ P.t = θ ∘ (uL O F n).t := funext fun i => by simp [fo.t, hψ, FlaggedLoci.eqn l (.zero i trivial)]
  have ψy (u g) : (P.c u g).y.map ψ.toRingHom = ((uL O F n).c u g).y.map θ := by
    rw [fo.c, map_mat]; ext i k
    by_cases e : i = k
    · simp [hψ, mat_zero, e, ψχ, FlaggedLoci.y_diag l]
    · simp [hψ, mat_zero, e, FlaggedLoci.eqn l (.cut u g i k (FlaggedLoci.across_univ (Fin.val_ne_of_ne e)))]
  have key : P.map ψ = (uL O F n).map θ := RankInduction₂.Loc.ext (by simp [fo.w_eq, hψ, FlaggedLoci.eqn l .w]) (by ext; simp [fo.δ, apply_ite ψ, hψ, ψχ]) ψt <| funext₂ fun u =>
    comp_ext (bs u) (ψt ▸ RankInduction₂.Rep.hom_map ψ.toRingHom (hP.comp u) :) ((FlaggedLoci.isLoc l).comp u) (fun m => El.ext (ψy u _) (funext fun i => by simp [ce, hψ]))
      fun g t => El.ext (ψy u g) (funext fun i => by simp [fo.tors u g t, FlaggedLoci.eqn l (.tors u g i t)])
  have mem (c) : P.co c ∈ maximalIdeal _ := fun u => θm c (by rw [← key, RankInduction₂.Rep.loc_co_map]; exact u.map ψ)
  obtain ⟨f, _, rfl⟩ : ∃ f : 𝕃 O F n →ₐ[O] MvPowerSeries (Var n V) O, IsLocalHom f ∧ (uL O F n).map f = P :=
    ⟨_, (Ser.isLocalHom_iff _).2 fun c => by rw [← FlaggedLoci.co_map, RankInduction₂.Loc.map_hom mem]; exact mem c, RankInduction₂.Loc.map_hom mem⟩
  have comp : θ = ψ.comp f := Ser.hom_ext _ _ fun c => by rw [← FlaggedLoci.co_map, ← key, RankInduction₂.Rep.loc_co_map, FlaggedLoci.co_map]; rfl
  rw [c_eq_algebraMap] at co fo sep
  refine ⟨f, ϖ, _, _, _, s, ir, co, fo, (locs_le_ker_iff_isLoc f).2 hP, ps_onto f ?_, fun x m => ?_, fun u i k ne e => r4 u i k ne (sep _ _ _ e),
    fun u g i h e m => by rw [r3 u i h e, wt u i g h e m]⟩
  · have δ : ∀ u g i, f ((uL O F n).δ u g i) = _ := fo.δ
    rintro ((_ | _) | ⟨u, m, i⟩ | ⟨⟨u, h⟩, m, i⟩)
    · exact ⟨_, fo.w_eq⟩
    · obtain ⟨g, -, e, un⟩ := fo.one
      replace e : f ((uL O F n).δ v g a) = s v g := by simp [δ, e, ad.ne.symm]
      obtain ⟨z, hz⟩ := (isUnit_of_map_unit f _ (e ▸ un :)).exists_left_inv
      have c : f (((uL O F n).c v g).y a b) = s v g * X (.inl true) := by simpa [mat, FrameChangeMatrix, matrixUnit_apply, ad.ne, ad.ne.symm] using congrFun₂ (fo.c v g) a b
      exact ⟨z * ((uL O F n).c v g).y a b, by rw [map_mul, c, ← e, ← mul_assoc, ← map_mul, hz, map_one, one_mul]⟩
    · exact ⟨_, ce u m i⟩
    · exact ⟨(uL O F n).δ u ((bs u).g m) i - 1, by simp [δ, fo.off u fun e => h (e ▸ hv), r2 u h, val u h]⟩
  · have z : algebraMap O R ϖ = 0 := (θ.commutes ϖ).symm.trans (FlaggedLoci.eqn l (.modp ϖ trivial ir.1))
    rw [comp]
    exact (Ideal.span_le (I := RingHom.ker ψ)).2 (by simp [Set.insert_subset_iff, hψ, z]) m

end ArtinAllFields.EF.Sh.AutomorphicLocus.LocusPaths
