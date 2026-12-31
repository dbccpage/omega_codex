import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.LowRank
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.OperatorCongruences
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.MovedPoints
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
open scoped PolarWords
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n k : ℕ} {O Γ Γ' R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] [CommRing R] [CommRing R']
  {Pa : Patched E O} [IsCNL R] [IsCNL R']

section
variable {A A' ι : Type} [CommRing A] [CommRing A'] {x : A →+* R} {Y : OperatorCalculus.Cx A} {z f f' : End Y} {j : ℤ} {I : Ideal R} {v : End Y → R}

theorem defines_val (d : OperatorCalculus.Defines x (maximalIdeal R) z j I v) {r : R}
    (h : ∀ (T : Type) [CommRing T] (g : R →+* T), (∀ f, OperatorCalculus.Val (g.comp x) z j f (g (v f))) → OperatorCalculus.Val (g.comp x) z j f (g r)) : v f - r ∈ I := by
  classical
  simpa using (d.unique (I' := I) (v' := Function.update v f r) (maximalIdeal_le_jacobson _) fun T _ g n => ⟨(d T g n).1, (d T g n).2.1, fun a => by
    obtain rfl | ne := eq_or_ne a f
    · simpa using h T g (d T g n).2.2
    · simpa [ne] using (d T g n).2.2 a⟩).2 f

theorem defines_lin (d : OperatorCalculus.Defines x (maximalIdeal R) z j I v) (c : A) (f f') : v (c • f + f') - (x c * v f + v f') ∈ I :=
  defines_val d fun T _ g h => by simpa using ((h f).smul c).add (h f')

theorem defines_smul (d : OperatorCalculus.Defines x (maximalIdeal R) z j I v) (c : A) (f) : v (c • f) - x c * v f ∈ I :=
  defines_val d fun T _ g h => by simpa using (h f).smul c

theorem defines_null (d : OperatorCalculus.Defines x (maximalIdeal R) z j I v) {c : A} (h : OperatorCalculus.Null x (c • 𝟙 Y)) : x c ∈ I := by
  have a : v 0 - x c ∈ I := defines_val d fun T _ g _ => by
    simpa using ((OperatorCalculus.val_one (x := g.comp x) (z := z) (j := j)).smul c).congr (f' := 0) null_self fun i => by
      rw [sub_zero]; exact (h i).of_ker (fun a h => by simp [h]) fun a h => h.map g
  simpa using sub_mem (defines_smul d 0 0) a

theorem defines_lift {φ : A →+* A'} {x : A' →+* R} {Y'} (L : OperatorCalculus.Lift φ Y Y') (d : OperatorCalculus.Defines (x.comp φ) (maximalIdeal R) z j I v) :
    ∃ v', OperatorCalculus.Defines x (maximalIdeal R) (L.map z) j I v' := by
  obtain ⟨I', v', h⟩ := OperatorCalculus.exists_defines (J := maximalIdeal R) (L.cuts (x := (residue R).comp x) (defines_ne d (residue R)).1)
  exact ⟨v', fun T _ g n => ⟨(h T g n).1, (OperatorCalculus.Cuts.ideal_lift (x := g.comp x) L (d T g n).1).trans (d T g n).2.1, (h T g n).2.2⟩⟩

variable [IsNoetherianRing A] {X : Cx A} {r : ℕ} {Φ : Frame r Y X} {u : Fin (r + 1) → A} {V : Bool → (Y ⟶ Y)} {dV : Fin (r + 1) → (Y ⟶ Y)}

theorem defines_const {x : (ℕ → A) →+* R} {z : End (pw X)} {v} (d : OperatorCalculus.Defines x (maximalIdeal R) z j I v) {c : A} (h : Null ⊥ 0 (c • mat (𝟙 X))) :
    x (fun _ => c) ∈ I := defines_null d (null_seq (x := x) (f := fun _ => c • 𝟙 X) bot_le fun _ => by rwa [mat_smul])

omit [IsNoetherianRing A] in
theorem prod_on (o : ι → Φ.FrameOperator) (Z : ι → (X ⟶ X)) (Z' : ι → (Y ⟶ Y)) (d : ι → ι) (c : A) (w : List ι) (h : ∀ l ∈ w, (o l).onX = Z l ∧ (o l).onE = c • Z' (d l)) :
    (w.map o).prod.onX = PolarWords.wd Z w ∧ (w.map o).prod.onE = c ^ w.length • PolarWords.wd Z' (w.map d) := by
  induction w with
  | nil => exact ⟨rfl, by rw [List.length_nil, pow_zero, one_smul]; rfl⟩
  | cons a w ih =>
    rw [List.forall_mem_cons] at h
    change (w.map o).prod.onX ≫ (o a).onX = _ ∧ (w.map o).prod.onE ≫ (o a).onE = _
    simp [ih h.2, h.1, PolarWords.wd_cons, pow_succ', mul_smul]

omit [Fact p.Prime] in
theorem exists_bdry (la : Φ.Laws p u j V dV) {P : ι → Prop} (Z : ι → (X ⟶ X)) (Z' : ι → (Y ⟶ Y)) (d : ι → ι) {c : A} {w : ℕ → List ι}
    (h : ∀ l, P l → ∃ o : Φ.FrameOperator, o.IsBdry u j ∧ o.onX = Z l ∧ o.onE = c • Z' (d l)) (hw : ∀ m, ∀ l ∈ w m, P l) :
    ∃ o : (frame Φ).FrameOperator, o.IsBdry (fun a _ => u a) j ∧ o.onX = OperatorCalculus.seq (fun m => PolarWords.wd Z (w m)) ∧
      o.onE = ((fun m => c ^ (w m).length) • OperatorCalculus.seq fun m => PolarWords.wd Z' ((w m).map d) : End (pw Y)) := by
  choose! o a b using h
  have k (m) := prod_on o Z Z' d c (w m) fun l h => b l (hw m l h)
  refine ⟨op fun m => ((w m).map o).prod, isBdry fun m => la.isBdry_prod (List.forall_mem_map.2 fun l h => a l (hw m l h)), ?_⟩
  simp only [op, k]
  exact ⟨rfl, rfl⟩

omit [Fact p.Prime] in
theorem exists_zeta (la : Φ.Laws p u j V dV) {P K : ι → Prop} (Z : ι → (X ⟶ X)) (Z' : ι → (Y ⟶ Y)) (d : ι → ι) {w : ℕ → List ι} {o : ι → Φ.FrameOperator} {b}
    (h : ∀ l, P l → (o l).IsZeta p u j ∧ (o l).onX = Z l ∧ (o l).onE = Z' (d l))
    (po : ∀ l l' (m : List ι), K l → K l' → (∀ x ∈ m, P x) → (o l * (m.map o).prod * o l').IsPolar p u j b)
    (hw : ∀ m, ∀ l ∈ w m, P l) (hk : ∀ m, ∃ l ∈ w m, K l) :
    ∃ o : (frame Φ).FrameOperator, o.IsZeta p (fun a _ => u a) j ∧ o.IsPolar p (fun a _ => u a) j b ∧ End.of o.onX = OperatorCalculus.seq (fun m => PolarWords.wd Z (w m)) ^ 2 ∧
      End.of o.onE = OperatorCalculus.seq (fun m => PolarWords.wd Z' ((w m).map d)) ^ 2 := by
  have ze {s : List ι} (k : ∀ l ∈ s, P l) := la.isZeta_prod (l := s.map o) (List.forall_mem_map.2 fun l m => (h l (k l m)).1)
  have h2 (m) := List.forall_mem_append.2 ⟨hw m, hw m⟩
  have k (m) := prod_on o Z Z' d 1 (w m ++ w m) fun l k => by simpa using (h l (h2 m l k)).2
  refine ⟨op fun m => ((w m ++ w m).map o).prod, isZeta fun m => ze (h2 m), isPolar fun m => ?_, ?_⟩
  · obtain ⟨l, a, c⟩ := hk m
    obtain ⟨s, t, e⟩ := List.append_of_mem a
    have hp := hw m
    rw [e] at hp ⊢
    have p1 : ((l :: (t ++ s) ++ [l]).map o).prod.IsPolar p u j b := by simpa [mul_assoc] using po l l (t ++ s) c c (by clear * - hp; grind)
    have p2 := (la.isPolar_mul (ze (by clear * - hp; grind)) p1 (ze (s := s) (by clear * - hp; grind))).1
    rw [← List.prod_append, ← List.map_append] at p2
    simpa [mul_assoc] using (la.isPolar_mul (ze (by clear * - hp; grind)) p2 (ze (s := t) (by clear * - hp; grind))).2
  · simp only [op, ↓k, one_pow, one_smul]
    simp only [PolarWords.wd, List.map_append, List.prod_append, sq]
    exact ⟨rfl, rfl⟩
end

variable (Pa) in
def Res (δ : S.Tor N →ₜ* Γ) (𝒮 : Set (S.Fam N)) (y : (ℕ → Iwasawa O Γ) →+* R) (B : Ideal R) (w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) (𝔞 : Ideal R)
    (val : (ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) → R) : Prop :=
  ∃ v, Cut y B (OperatorCalculus.seq fun m => (Pa.ch δ).word 𝒮 (w m)) (topDeg F N) 𝔞 v ∧ ∀ f, val f = v (OperatorCalculus.seq fun m => (Pa.ch δ).word 𝒮 (f m))

variable (S) in
structure Fib (W : Ideal R) (ν : Iwasawa R S.LevelClassGroup) : Prop where
  mem : S.int ν 1 ∈ maximalIdeal R
  mem' : S.int ν F.dε ∈ maximalIdeal R
  un : ∃ a ∈ S.U, IsUnit (S.der ν (S.kummerClass a))
  reg : Reg W (S.int ν 1)
  reg' : Reg (W ⊔ Ideal.span {S.int ν 1}) (S.int ν F.dε)

variable [PComplete p R] (H : Pa.Imports) (hS : S.Large) {e : ℕ → Bool} {y : (ℕ → Iwasawa O Γ) →+* R} {B : Ideal R} {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)}
  {val : (ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) → R}
include H hS

theorem Res.exists_measure {δ : S.Tor (n + 1) →ₜ* Γ} {𝔞} (h : Res Pa δ (S.ends e _) y B w 𝔞 val) (χ : S.LevelClassGroup →ₜ* Γ) :
    ∃ ν : Iwasawa R S.LevelClassGroup, ∀ f, S.IsFn f → val (fun _ => [divBy O χ f]) - S.int ν f ∈ 𝔞 := by
  obtain ⟨v, c, hv⟩ := h
  refine CyclicPatchedModules.exists_measure _ _ fun f f' a b => ?_
  have := defines_lin c.2 (fun _ => 1) (Pa.onSeq δ e fun _ => [divBy O χ f]) (Pa.onSeq δ e fun _ => [divBy O χ f'])
  rw [← onSeq_lin e H hS δ 1 (isLetter_divBy _ a) (isLetter_divBy _ b), ← divBy_add, ← Pi.one_def, map_one, one_mul] at this
  simpa only [hv] using this

set_option maxHeartbeats 500000 in
theorem step [FFinite p R] [FFinite p R'] {δ : S.Tor (n + 2) →ₜ* Γ} {y₀ : Pt O _ R'} {ι 𝔞₀} (o : IsOverStalk δ (base y) y₀ ι) (cyc : IsCyc S y₀ 𝔞₀)
    (hw : ∀ m, AllLetters (w m)) (po : ∀ m, ∃ l ∈ w m, Kills (Ideal.span {(p : Iwasawa O Γ)}) (δ.comp (S.glob (Fin.last _))) l)
    (hp : (p : R) ∈ B) (hI : (S.GlobalCharacterIdeal O (Fin.last _)).map ((base y).pull δ) ≤ B)
    (res : Res Pa (δ.comp (S.trunc _)) (S.ends e _) y B (fun m => Pa.down δ (n + 1) (w m)) (𝔞₀.map ι) val) {ν}
    (hν : ∀ f, S.IsFn f → val (fun _ => [divBy O (δ.comp (S.glob (Fin.last _))) f]) - S.int ν f ∈ 𝔞₀.map ι)
    (d : Fib S ((maximalIdeal R').map ι ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map ((base y).pull δ) ⊔ (tors O Γ).map (base y)) ν) :
    ∃ (𝔞 val' : _) (c : Oˣ), Res Pa δ (S.ends e _) y B w 𝔞 val' ∧ IsCyc S ((base y).pull δ) 𝔞 ∧
      IsRankStep S (fun a => ((base y).chr (δ (S.emb (Fin.last _) a)) : R)) (e (n + 1)) (S.int ν) (𝔞₀.map ι) 𝔞 ∧ 𝔞₀.map ι ≤ 𝔞 ⊔ B ∧
      ∀ f, (∀ m, AllLetters (f m)) → val' f - y (fun m => algebraMap O _ c ^ (f m).length) * val (fun m => Pa.down δ (n + 1) (f m)) ∈ 𝔞 ⊔ B := by
  obtain ⟨r, b, Φ, hb, sp, la, ⟨Z, bd, z1, z2⟩, bdry, -⟩ := (H.at' hS.toFull Γ).framed δ o.par e
  have := FFinite.of_completeNoetherianLocal p O
  obtain ⟨c, hc⟩ := bdry S le_rfl
  have tl : shift (δ.comp (S.glob (Fin.last _))) (Pa.katz S) = Pa.tail δ le_rfl (n + 1) := by
    rw [PolarWords.tail_succ Pa δ le_rfl le_rfl, PolarWords.tail_top, one_mul, PolarWords.comp_lower]
  rw [PolarWords.comp_lower] at hc
  rw [tl] at z1 hc
  obtain ⟨z, ze, pol, zX, zE⟩ := exists_zeta la _ ((Pa.ch (δ.comp (S.trunc _))).Z _ S) _ z1 z2 hw fun m =>
    (po m).imp fun l h => ⟨h.1, h.2.1, fun j hj => Ideal.mem_sup_left (h.2.2 j hj)⟩
  obtain ⟨v, cut, hv⟩ := res
  have cE : Cut y B (End.of z.onE) (topDeg F (n + 1)) (𝔞₀.map ι) v := by rw [zE]; exact cut_sq.2 cut
  simp only [hv, show ∀ l, (Pa.ch (δ.comp (S.trunc _))).word (S.ends e _) [l] = _ from fun l => on_one (l := l)] at hν
  have bU (a) : b a ∈ S.U := by obtain ⟨_, h, k⟩ := hb; cases a using Fin.cases <;> simp [h, k]
  have uB {a} (h : a ∈ S.U) : ((base y).chr (δ (S.emb (Fin.last _) a)) : R) - 1 ∈ B := hI (by
    rw [Fld.Lev.GlobalCharacterIdeal, Pt.map_augIdeal, ← Pt.chr_pull]; exact Ideal.subset_span ⟨_, ⟨a, h, rfl⟩, rfl⟩)
  have hu (g) : y (fun _ => of O g - 1) = (base y).chr g - 1 := ((base y).map_sub _ 1).trans (by rw [map_one]; rfl)
  obtain ⟨𝔞, v', one, df, ru, bv⟩ := o.rung (e := e (n + 1)) (μ := ν) cyc (laws la) (isSplit sp) ze pol (x := y) (.of_comp o.stalk.etale (.pi p _ ℕ)) hb
    (fun _ => hu _) cE.1 cE.2
    (fun s => Ideal.mem_sup_left <| hν _ (by split_ifs; exacts [isFn_one, by simp only [F.ε_eq]; exact isFn_one.add (isFn_dε.smul _)]))
    (fun a => Ideal.mem_sup_left <| hν _ (isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU (BaseChange₃.hypU_of_full hS.toFull) (bU a)).1)) rfl d.1 d.2 d.3 d.4 d.5
  rw [show topDeg F (n + 1) - F.d * (n + 1 : ℕ) = topDeg F (n + 2) by simp [topDeg, Nat.choose_succ_succ (n + 1)]; ring] at one df
  have cX : Cut y B (End.of z.onX) _ 𝔞 v' := ⟨one, df, ((laws la).riesz (isSplit sp) ze pol (fun a ha => ⟨1, by
    rw [pow_one]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (sup_le (c := B.comap y) ?_ (Ideal.span_le.2 (Set.range_subset_iff.2 fun a => ?_)) ha)
    · rwa [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    · exact Ideal.mem_comap.2 (hu _ ▸ uB (bU a))⟩) cE.3).1⟩
  rw [zX, cut_sq] at cX
  have le : 𝔞₀.map ι ≤ 𝔞 ⊔ B := by
    obtain ⟨σ, -, s, -, t⟩ := ru
    obtain ⟨a, -, ha⟩ := s.unit
    exact (le_sup_left.trans (le_sup_left.trans (t.quot a ha).ge)).trans (sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).2 (uB a.2)) _)
  refine ⟨𝔞, _, c, ⟨v', cX, fun _ => rfl⟩, o.isCyc cyc ru fun a ha => ?_, ru, le, fun f hf => ?_⟩
  · rw [← hu]; exact defines_const df ((basic e H hS δ).central a ha)
  · obtain ⟨g, g1, g2, g3⟩ := exists_bdry la _ ((Pa.ch (δ.comp (S.trunc _))).Z _ S) _ hc hf
    have := sup_le_sup_left hI _ (bv g g1)
    rw [g2, g3] at this
    rw [hv]
    exact SModEq.sub_mem.1 ((SModEq.sub_mem.2 this).trans (SModEq.sub_mem.2 (le (defines_smul cut.2 _ _))))

end ArtinAllFields.CyclicPatchedModules.MovedPoints
