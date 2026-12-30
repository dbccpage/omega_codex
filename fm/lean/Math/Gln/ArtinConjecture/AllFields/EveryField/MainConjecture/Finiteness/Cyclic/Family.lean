import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Cyclic.Point
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Cyclic.Symmetric
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
noncomputable section
namespace ArtinAllFields.EF.MC.TupleFiniteness.CyclicFiniteness
open ArtinSoluble Gal ArtinSoluble.CA IsLocalRing Polynomial FlagPathCongruence
variable {p n r i : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A : Set (Place p)} {B₀ B D : Type} [CommRing B₀] [IsCNL B₀] [CommRing B] [IsCNL B] [CommRing D] [IsCNL D]
  {b : Fin r → F.G} {α : F.G → ZMod (p ^ i)} {β : F.G → ℤ_[p]}

variable (S A α) in
structure IsCyc (Q : GPt F n D) (Z : Mat n D) : Prop where
  pt : IsLocPt (.std F A) S Q
  η : Q.η = 0
  mem : ∀ i k, Z i k ∈ maximalIdeal D
  pow : ∀ g, Ot.of Q.t (Q.x g).y = (Ot.of Q.t Z + 1) ^ (α g).val
  dvd : (toMat Q.t Z).charpoly ∣ (X + 1) ^ p ^ i - 1

abbrev W (F : Fld E) (n r : ℕ) : Type := (wildLev F).primes × Fin (n + 1) × Fin (n + 1) ⊕ Fin r × Fin n
variable (A b) in
def coords (Q : GPt F n D) (Z : Mat n D) : V n (W F n r) → D
  | .inl j => Q.t j | .inr (.inl a) => Z a.1 a.2 | .inr (.inr (.inr a)) => (Q.x (b a.1)).e a.2
  | .inr (.inr (.inl a)) => Q.k a.1 a.2.1 a.2.2 - ((Frame.std F A).o n D).k a.1 a.2.1 a.2.2

variable (hF : F.F1) (l1 : S.L1) (deep : S.IsDeep) (hα : α ∈ (wildLev F).homs (ZMod (p ^ i))) (hβ : CyclicFiniteness.IsLift S α β)
include hF l1 deep hα hβ

variable (A) in
theorem exists_family [IsDomain B] {π} (hb : CyclicFiniteness.IsBasis S b π) (ι : B₀ →+* B) (f₀ : B →+* D) (pm : (p : D) ∈ maximalIdeal D) (v : V n (W F n r) → B) (mv : ∀ s, v s ∈ maximalIdeal B) (ne : ∀ s, v s ≠ 0)
    (l : (vm v).charpoly ∈ lifts ι) (d₀ : (vm v).charpoly.map f₀ ∣ (X + 1) ^ p ^ i - 1) : ∃ P : GPt F n B, IsLocPt (.std F A) S P ∧
      (∀ c, (pointData P).co c ∈ maximalIdeal B ∧ ι.IsIntegralElem ((pointData P).co c)) ∧ ∀ (f : B →+* D) Q Z, IsLocalHom f → IsCyc S A α Q Z → f ∘ v = coords A b Q Z → P.map f = Q := by
  have hp : (p : B) ∈ maximalIdeal B := fun u => pm (by simpa using u.map f₀)
  obtain ⟨y, y1, dv, res, cont, int, ch⟩ := exists_powers D hp ι (vt v) (Z := vz v) (fun _ _ => mv _) l
  have kd {z : ℤ_[p]} (h : PadicInt.toZModPow i z = 0) : ((p ^ i : ℕ) : ℤ_[p]) ∣ z := by simpa using Ideal.mem_span_singleton.1 ((PadicInt.ker_toZModPow i).le h)
  have (w : F.Prime) : ∃ η : Fin (n + 1) → B₀, (Deep w → y (β (tau w)) - 1 = ∑ i, ι (η i) • (y (β (frob w)) - 1) ^ i.1) ∧ (¬ (Deep w ∧ w.place ∈ S) → η = 0) ∧
      ∀ f : B →+* D, (vm v).charpoly.map f ∣ (X + 1) ^ p ^ i - 1 → ∀ i, f (ι (η i)) = 0 := by
    by_cases z : Deep w → β (tau w) = 0
    · exact ⟨0, fun d => by simp [z d], by simp, by simp⟩
    obtain ⟨d, z⟩ := Classical.not_imp.1 z
    have τ := (isTau_tau d.not_wild).1.1.1
    exact (ch _ ((hβ.deep w d).resolve_left z) _ _ (kd ((hβ.red _).trans (homs_unr hα ⟨_, d.not_wild, τ⟩)))).imp fun η h =>
      ⟨fun _ => h.1, fun k => (z (homs_unr hβ.mem ⟨_, fun m => k ⟨d, m⟩, τ⟩)).elim, h.2⟩
  choose η η1 η2 η3 using this
  obtain ⟨k, hk⟩ : ∃ k : F.Prime → Mat n B, ∀ w i l, k w i l = ((Frame.std F A).o n B).k w i l +
    if h : Wild w ∧ Out (up w) i l then v (.inr (.inr (.inl (⟨w, mem_wildLev.2 h.1⟩, i, l)))) else 0 := ⟨_, fun _ _ _ => rfl⟩
  have out {u} {i l : Fin (n + 1)} : ¬ Out u i l ↔ Out (!u) i l ∨ i = l := by cases u <;> simp [Out] <;> omega
  have pre : Pre S A (vt v) (fun g => (Ot.of _).symm (y (β g))) k fun w i => ι (η w i) :=
    ⟨hp, fun _ => mv _, fun _ => res _, fun g h => by rw [hβ.mem.1, y.map_add_eq_mul]; rfl, fun i l => (cont i l).comp (S.mem_homs_padic.1 hβ.mem).2.1,
      fun g m => by simp [homs_unr hβ.mem m], fun v w g m => by simp [hβ.wild v w g m],
      fun w => ⟨fun i l o => by simp [hk, out.2 (.inl o), (FlagPaths.uni_o _ w).1 i l o], fun i => by simp [hk, out.2 (.inr rfl), (FlagPaths.uni_o _ w).2 i]⟩,
      fun w t => Matrix.ext (by simp [hk, t]), fun w => cg_iff.2 fun i l => by rw [hk, add_sub_cancel_left]; split_ifs; exacts [mv _, zero_mem _],
      fun w i u => (u.map f₀).ne_zero (η3 w f₀ d₀ i), fun w d => (Ot.of (vt v)).injective (by simpa [orderPolyShift] using eq_add_of_sub_eq' (η1 w d)), fun w h => funext (by simp [η2 w h])⟩
  obtain ⟨e, pt, he⟩ := pre.lift (fun _ => mem_nonZeroDivisors_of_ne_zero (ne _)) hF l1 deep hb (fun m j => v (.inr (.inr (.inr (m, j))))) fun _ _ => mv _
  refine ⟨_, pt, fun c => ?_, fun f Q Z _ h ef => ?_⟩
  · obtain (_ | ⟨w, g, i⟩) | ⟨w, i⟩ | ⟨w, i⟩ := c <;> simp only [RankInduction₂.Dat.co, RankInduction₂.Par.co, pointData]
    · exact ⟨zero_mem _, ι.isIntegralElem_zero⟩
    · simp only [GPt.δ, GPt.loc, pre.wild w w.2 g g.2]
      rw [uconj_central (pre.uni _) _ rfl]; simpa using ι.isIntegralElem_zero
    · exact ⟨pre.η_mem _ _, ι.isIntegralElem_map⟩
    · rw [show GPt.mat _ (frob w.1) - 1 = Ot.mat (vt v) (y (β (frob w.1)) - 1) from ?_]
      · exact ⟨coeff_mem (vt v) (Z := (Ot.of _).symm (y (β (frob w.1))) - 1) (cg_iff.1 (res _)) i.2, int _ _⟩
      · rw [map_sub, map_one]; rfl
  have ev (s) : f (v s) = coords A b Q Z s := congrFun ef s
  have et : f ∘ vt v = Q.t := funext fun _ => ev _
  have ey (g) : otMapRingHom f et (y (β g)) = Ot.of Q.t (Q.x g).y := by
    have nat (m : ℕ) : otMapRingHom f et (y m) = (Ot.of Q.t Z + 1) ^ m := by
      rw [← nsmul_one, y.map_nsmul_eq_pow, map_pow, y1, map_add, map_one, ← show (vz v).map f = Z from Matrix.ext fun _ _ => ev _]; rfl
    rw [← add_sub_cancel ((α g).val : ℤ_[p]) (β g), y.map_add_eq_mul, map_mul, nat, h.pow, one_of_dvd (otMapRingHom f et) (dv _ _ (kd ?_)), mul_one]
    · rw [nat]; simpa [sub_eq_zero] using aeval_eq_zero_of_dvd_aeval_eq_zero h.dvd (Ot.aeval_charpoly Q.t Z)
    · rw [map_sub, hβ.red, map_natCast, ZMod.natCast_zmod_val, sub_self]
  refine pt_ext hb (pt.map f) h.pt et (funext fun w => Matrix.ext fun i l => ?_) (.trans (funext₂ fun w => η3 w f ?_) h.η.symm) ey (fun m j => (congrArg f (he m j)).trans (ev _)) Z
    (fun g => h.pow g ▸ pow_mem (add_mem (Algebra.self_mem_adjoin_singleton _ _) (one_mem _)) _) fun w m g d => (Ot.of Q.t).injective (by simp [← ey, hβ.wild w m g d])
  · change f (k w i l) = _
    rw [hk, map_add, show f (((Frame.std F A).o n B).k w i l) = ((Frame.std F A).o n D).k w i l from Univ.map_o f (.k w i l)]
    split_ifs with o
    · rw [ev]; exact add_sub_cancel _ _
    rw [map_zero, add_zero]
    by_cases t : Wild w; swap
    · simp [h.pt.k_tame w t, Frame.o, t, Matrix.one_apply]
    obtain o | rfl := out.1 fun k => o ⟨t, k⟩
    · rw [(FlagPaths.uni_o _ w).1 i l o, (h.pt.uni w).1 i l o]
    · rw [(FlagPaths.uni_o _ w).2, (h.pt.uni w).2]
  · rw [← Matrix.charpoly_map, map_matrixOfValues, ef]; exact h.dvd

theorem eq_of_charpoly {O Λ : Type} [CommRing O] [IsCNL O] [IsDomain O] [CommRing Λ] [IsCNL Λ] [Algebra O Λ] [Algebra O D] {P : GPt F n Λ} {T} (le : S ≤ T) (U : IsUniv O (.std F A) T P)
    {z z' : Λ →ₐ[O] D} (lz : IsLocalHom z) (lz' : IsLocalHom z') {Z Z'} (h : IsCyc S A α (P.map z) Z) (h' : IsCyc S A α (P.map z') Z')
    (e : (toMat (P.map z).t Z).charpoly = (toMat (P.map z').t Z').charpoly) {x} (int : ((pointData P).hom O).toRingHom.IsIntegralElem x) : z x = z' x := by
  obtain ⟨r, b, π, hb⟩ := CyclicFiniteness.exists_basis hF l1 deep
  have := U.loc
  have : IsLocalHom (algebraMap O D) := ⟨fun a u => U.loc.1 _ (lz.1 _ (by rwa [z.commutes]))⟩
  have (σ : Type) [Finite σ] : IsCNL (MvPowerSeries σ O) := { isAdicComplete := isAdicComplete_mvPowerSeries σ }
  have (σ : Type) : IsLocalHom (algebraMap O (MvPowerSeries σ O)) := ⟨fun a u => by simpa [MvPowerSeries.algebraMap_apply] using u.map MvPowerSeries.constantCoeff⟩
  have : IsDomain (MvPowerSeries (V n (W F n r)) O) := NoZeroDivisors.to_isDomain _
  have mX (s) : MvPowerSeries.X s ∈ maximalIdeal (MvPowerSeries (V n (W F n r)) O) := by simp [MvPowerSeries.isUnit_iff_constantCoeff]
  have me (i : Fin (n + 1)) : es (i + 1) (vm MvPowerSeries.X) ∈ maximalIdeal (MvPowerSeries (V n (W F n r)) O) := by
    rw [← Ideal.unit_mul_mem_iff_mem _ (isUnit_neg_one.pow (i.1 + 1)), ← charpoly_coeff_eq_elementarySymmetric i.2]
    exact coeff_mem _ (fun _ _ => mX _) (by omega)
  obtain ⟨ι, hι⟩ := exists_eval (R := O) _ _ me
  have ev {Q : GPt F n D} {Z} (h : IsCyc S A α Q Z) : ∃ f : MvPowerSeries (V n (W F n r)) O →ₐ[O] D, IsLocalHom f ∧ f.toRingHom ∘ MvPowerSeries.X = coords A b Q Z := by
    have m (s) : coords A b Q Z s ∈ maximalIdeal D := by
      have z {b : D} (h : b - 0 ∈ nonunits D) : b ∈ maximalIdeal D := by rwa [sub_zero] at h
      obtain j | a | a | a := s
      exacts [z (h.pt.mem (.t j)), h.mem _ _, h.pt.mem (.k _ _ _), z (h.pt.mem (.e _ _))]
    obtain ⟨f, hf⟩ := exists_eval (R := O) _ _ m
    refine ⟨f, ⟨fun a u => by_contra fun k => ?_⟩, funext hf⟩
    have : f _ ∈ maximalIdeal D := (Ideal.span_le (I := (maximalIdeal D).comap f)).2 (Set.range_subset_iff.2 fun s => show f _ ∈ maximalIdeal D from hf s ▸ m s)
      (ker_constantCoeff.le (show a - algebraMap O _ a.constantCoeff ∈ _ by simp [MvPowerSeries.algebraMap_apply]))
    rw [map_sub, f.commutes, Submodule.sub_mem_iff_left _ (map_nonunit _ _ (MvPowerSeries.isUnit_iff_constantCoeff.not.1 k))] at this
    exact this u
  obtain ⟨f, lf, ef⟩ := ev h
  obtain ⟨f', lf', ef'⟩ := ev h'
  obtain ⟨Q, pt, hk, sp⟩ := exists_family A hF l1 deep hα hβ hb ι.toRingHom f.toRingHom h.pt.p_mem MvPowerSeries.X mX (fun s => nonZeroDivisors.ne_zero MvPowerSeries.X_mem_nonzeroDivisors)
    ((lifts_iff_coeff_lifts _).2 fun k => by
      obtain lt | rfl | lt := lt_trichotomy k (n + 1)
      · obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 1), k = n + 1 - (i + 1) := ⟨⟨n - k, by omega⟩, by simp only; omega⟩
        exact ⟨(-1) ^ (i.1 + 1) * .X i, by rw [charpoly_coeff_eq_elementarySymmetric i.2]; simp [hι]⟩
      · exact ⟨1, by simpa using (vm (MvPowerSeries.X (σ := V n (W F n r)) (R := O))).charpoly_monic.coeff_natDegree.symm⟩
      · exact ⟨0, by rw [map_zero, coeff_eq_zero_of_natDegree_lt (by simpa)]⟩) (by rw [← Matrix.charpoly_map, map_matrixOfValues, ef]; exact h.dvd)
  obtain ⟨w, ⟨lw, rfl⟩, -⟩ := U.lift _ Q ⟨pt.1.mono le, pt.2, pt.3⟩
  have fac {z : Λ →ₐ[O] D} {f : MvPowerSeries (V n (W F n r)) O →ₐ[O] D} {Z} (lz : IsLocalHom z) (h : IsCyc S A α (P.map z) Z) (lf : IsLocalHom f) (ef : f.toRingHom ∘ MvPowerSeries.X = coords A b (P.map z) Z) : z = f.comp w :=
    (U.lift D _ ⟨h.pt.1.mono le, h.pt.2, h.pt.3⟩).unique ⟨lz, rfl⟩ ⟨⟨fun _ u => lw.1 _ (lf.1 _ u)⟩, sp f.toRingHom _ _ ⟨lf.1⟩ h ef⟩
  have co (c) : (pointData (P.map w.toRingHom)).co c = w.toRingHom ((pointData P).co c) := by
    generalize w.toRingHom = w
    obtain (_ | _) | _ | _ := c <;> simp only [RankInduction₂.Dat.co, RankInduction₂.Par.co, pointData, GPt.δ_map, GPt.mat_map, GPt.map_η, Function.comp, map_zero, ← coeff_map, ← Matrix.charpoly_map, ← RingHom.mapMatrix_apply, map_sub, map_one]
  replace hk (c) : w ((pointData P).co c) ∈ maximalIdeal _ ∧ ∃ a, w ((pointData P).co c) = ι a := by
    rw [← show (pointData (P.map w)).co c = w ((pointData P).co c) from co c]; exact (hk c).imp_right (closed ι hι)
  choose m a ha using hk
  have eX := Ser.ev_X (O := O) (a := (pointData P).co) fun c u => m c (u.map w)
  have eX' := Ser.ev_X (O := O) (a := a) fun c u => m c (ha c ▸ u.map ι)
  have := (Ser.isLocalHom_iff (w.comp ((pointData P).hom O))).2 fun c => by rw [AlgHom.comp_apply, RankInduction₂.Dat.hom, eX]; exact m c
  have := (Ser.isLocalHom_iff (ι.comp (Ser.ev O a))).2 fun c => by rw [AlgHom.comp_apply, eX', ← ha]; exact m c
  have : w.toRingHom.comp ((pointData P).hom O).toRingHom = ι.toRingHom.comp (Ser.ev O a).toRingHom :=
    congrArg AlgHom.toRingHom (Ser.hom_ext (w.comp ((pointData P).hom O)) (ι.comp (Ser.ev O a)) fun c => by simp only [AlgHom.comp_apply, RankInduction₂.Dat.hom, eX, eX', ha])
  obtain ⟨y, hy⟩ := closed ι hι (r := w x) (RingHom.IsIntegralElem.of_comp (this ▸ int.map w.toRingHom))
  rw [fac lz h lf ef, fac lz' h' lf' ef', AlgHom.comp_apply, AlgHom.comp_apply, hy]
  refine series_ext (maximalIdeal D) (φ := f.comp ι) (ψ := f'.comp ι) (fun i => ?_) (fun i u => me i (hι i ▸ lf'.1 (ι _) u)) y
  change f.toRingHom (ι _) = f'.toRingHom (ι _)
  rw [hι, map_elementarySymmetric_matrix, map_elementarySymmetric_matrix, map_matrixOfValues, map_matrixOfValues, ef, ef']
  exact es_eq_of_charpoly_eq e i

end ArtinAllFields.EF.MC.TupleFiniteness.CyclicFiniteness
