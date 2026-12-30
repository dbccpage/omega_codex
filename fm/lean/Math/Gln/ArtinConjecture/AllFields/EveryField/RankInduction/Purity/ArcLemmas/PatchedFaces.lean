import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ProductFormula
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.PerfectFace
open CategoryTheory MonoidalCategory Limits HomologicalComplex _root_.ArtinAllFields.Cx Sh Sh.Kunneth₂
open ArtinAllFields.OperatorCalculus (Htpy tens)
variable {A : Type} [CommRing A] {P Q Y Z : ArtinAllFields.OperatorCalculus.Cx A} {u u' r : A} {t : ℤ}

theorem perf_dvd (h : Perf u Y) (d : u ∣ u') : Perf u' Y := h.imp fun _ h i => (h i).imp fun k h => by
  obtain ⟨c, rfl⟩ := d
  rw [mul_comm, mul_pow, mul_smul]; exact h.smul _

theorem perf_mid {i : P ⟶ Y} {q : Y ⟶ Z} (w : ArtinAllFields.OperatorCalculus.WeakKer i q) : Perf u P → Perf u Z → Perf u Y := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨b + a, fun j =>
  have ⟨k, ha⟩ := ha j; have ⟨l, hb⟩ := hb j
  ⟨k + l, ArtinAllFields.OperatorCalculus.RieszCalculus.of_eq (ArtinAllFields.OperatorCalculus.RieszCalculus.ghost (α := u ^ l • 𝟙 Y) (β := u ^ k • 𝟙 Y) w (by simpa using hb.precomp q) (by simpa using ha.postcomp i)) (by simp [pow_add, mul_smul])⟩⟩

theorem exists_fac {ρ} (B : Betti u Y ρ) (ab : Above t Y) (J : ℤ) : ∃ (k : ℕ) (φ : _), Htpy (u ^ k • 𝟙 Y) φ ∧ ∀ j ≥ J, Fac (ρ j) (φ.f j) := by
  refine down t (fun J _ => ⟨0, _, ⟨.refl _⟩, fun j _ => ⟨0, 0, fun _ => (ab j (by omega) _).trans (by simp)⟩⟩) (fun j ⟨k, g, e, z⟩ => ?_) J
  obtain ⟨l, φ, e', r⟩ := (B j).imp fun _ => rank_iff.1
  refine ⟨k + l, φ ≫ g, by simp [ho_eq, ← ho_eq.1 e, ← ho_eq.1 e']; module, fun n le => ?_⟩
  obtain rfl | lt := le.eq_or_lt
  exacts [r.post _, (z n lt).pre _]

theorem perf_tensor (aP : Above t P) (aQ : Above t Q) : Perf u P → Perf u Q → Perf u (P ⊗ Q) := by
  refine fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.onFinset (a.support + b.support) (fun n => Fintype.card (Σ i : Finset.Icc (n - t) t, Fin (a (n - i)) × Fin (b i))) fun n h => ?_, fun n => ?_⟩
  · obtain ⟨i, x, y⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h)
    exact Finset.mem_add.2 ⟨_, Finsupp.mem_support_iff.2 x.pos.ne', _, Finsupp.mem_support_iff.2 y.pos.ne', sub_add_cancel ..⟩
  obtain ⟨k, φ, e, f⟩ := exists_fac ha aP (n - t)
  obtain ⟨l, ψ, e', g⟩ := exists_fac hb aQ (n - t)
  exact ⟨k + l, rank_iff.2 ⟨_, pow_add u k l ▸ htpy_scalar e e', rank_tensor aP aQ f g⟩⟩

def Kills (u r : A) (Y : ArtinAllFields.OperatorCalculus.Cx A) : Prop := ∀ {C : Type} [CommRing C] (f : A →+* C), IsUnit (f u) → ∀ j (z : ((tens f).cx.obj Y).homology j), f r • z = 0

theorem smul_homology (h : Htpy (r • 𝟙 Y) 0) (j) (z : Y.homology j) : r • z = 0 := by
  have e : homologyMap (r • 𝟙 Y) j = r • homologyMap (𝟙 Y) j := ShortComplex.homologyMap_smul ((shortComplexFunctor _ _ j).map (𝟙 Y)) r
  rw [h.some.homologyMap_eq, homologyMap_zero, homologyMap_id] at e
  exact congr($(e).hom z).symm

section
variable {d : ℤ} {e : (P ⊗ Q)⟦d⟧ ⟶ Y} (c : Betti u (CochainComplex.mappingCone e) 0)
include c

theorem perf_face (aP : Above t P) (aQ : Above t Q) (hP : Perf u P) (hQ : Perf u Q) : Perf u Y :=
  have ⟨ρ, B⟩ := perf_tensor aP aQ hP hQ
  perf_mid (ArtinAllFields.OperatorCalculus.weakKer_of_dist (HomotopyCategory.mappingCone_triangleh_distinguished e)) ⟨ρ.comapDomain (· + d) (add_left_injective d).injOn, betti_shift B d⟩ ⟨0, c⟩

theorem kills_face (h : Htpy (r • 𝟙 P) 0 ∨ Htpy (r • 𝟙 Q) 0) : Kills u r Y := fun f un j z => by
  obtain ⟨h⟩ : Htpy (r • 𝟙 (P ⊗ Q)) 0 := h.elim
    (fun h => by simpa only [mul_one, ← tensorHomBilinear_apply, map_zero, LinearMap.zero_apply] using htpy_scalar (Q := Q) (v := 1) h ⟨.refl _⟩)
    fun h => by simpa only [one_mul, ← tensorHomBilinear_apply, map_zero] using htpy_scalar (P := P) (u := 1) ⟨.refl _⟩ h
  have k : Htpy ((tens f).cx.map (r • 𝟙 ((P ⊗ Q)⟦d⟧))) ((tens f).cx.map 0) := ⟨(tens f).F.mapHomotopy (h.shift d)⟩
  rw [show (tens f).cx.map (r • 𝟙 ((P ⊗ Q)⟦d⟧)) = f r • (tens f).cx.map (𝟙 _) from hom_ext _ _ fun _ => (tens f).smul _ _, CategoryTheory.Functor.map_id, Functor.map_zero] at k
  obtain ⟨e, -⟩ := c.isHomotopyEquivalence_coeff_map (tens f) un
  obtain ⟨z, rfl⟩ := (e.toHomologyIso j).toLinearEquiv.surjective z
  rw [← map_smul, smul_homology k, map_zero]
end

variable {p N M n n' : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)] {x : StageRingProduct R →+* A} {y : Datum N (StageRingProduct R) S}

theorem bop_push_one (φ : ∀ i : StageIndex₂, R' i.1 →+* R i.1) {𝒜 : ℕ → Set (Pos D.K)} {B : Sh.Blk N M D.K} {π} (h : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m)) :
    (D.blockPatchedOperator x 𝒜 (D.push S φ (1 : D.Ops N S R')) y B).app π = 𝟙 _ := by
  rw [show D.push S φ (1 : D.Ops N S R') = 1 from funext fun i => (Oper.pushHom (φ i) le_rfl).map_one]
  exact NatTrans.congr_app (patchOp_one _ _ _ _ _ h) π

theorem bop_push_mul (φ : ∀ i : StageIndex₂, R' i.1 →+* R i.1) {𝒜 : ℕ → Set (Pos D.K)} {B : Sh.Blk N M D.K} {π} (T U : D.Ops N S R') :
    (D.blockPatchedOperator x 𝒜 (D.push S φ (T * U)) y B).app π = (D.blockPatchedOperator x 𝒜 (D.push S φ U) y B).app π ≫ (D.blockPatchedOperator x 𝒜 (D.push S φ T) y B).app π := by
  rw [show D.push S φ (T * U) = D.push S φ T * D.push S φ U from funext fun i => (Oper.pushHom (φ i) le_rfl).map_mul (T i) (U i)]
  exact NatTrans.congr_app (patchOp_mul ..) π

theorem above_ocx_bot (t : ℕ) : Above t (D.patchedFlagComplex x ⊥ y) := fun j l _ =>
  have : Subsingleton ((D.patchedFlagComplex x ⊥ y).X j) := Tot.subsingleton_patF_obj_X_of_isZero x _ j fun _ => Tot.isZero_cx_X_of_pos _ (by omega)
  this.elim _ _

theorem perf_sum {y : Datum (n + n') (StageRingProduct R) S} {y₁ y₂} (h : y.IsSum y₁ y₂) (k : Perf (p * x y₁.disc) Y ∨ Perf (p * x y₂.disc) Y) : Perf (p * x y.disc) Y := by
  rw [← map_natCast x, ← map_mul]
  exact k.elim (perf_disc (Fin.castAddEmb n') (by simp [h.δ])) (perf_disc (Fin.natAddEmb n) (by simp [h.δ]))

theorem central_stage [Algebra ℤ_[p] A] {L} {δ : Fin N → (Af D.K)ˣ →* Aˣ} (h : IsChar p L δ) (𝒜) (m : r ∈ contributionIdeal L δ fun _ => .range N) :
    Htpy (r • 𝟙 (functionChainComplex D.X L (D.X.principalSeriesAt A L δ) 𝒜)) 0 := Pat.htpy_scalar (Pat.isDG_ordinaryChains D.X L δ 𝒜) (ArtinAllFields.Cx.central D.X h 𝒜 m)

theorem homotopic_zero_patF_smul (ae : FactorsThroughGerm x) {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (r : StageRingProduct R) (h : ∀ᶠ i in StageUltrafilter₃, Htpy (r i • 𝟙 (Y i)) 0) : Htpy (x r • 𝟙 ((patchingFunctor x).obj Y)) 0 := by
  simpa only [pow_one, map_zero] using htpy_pt_of_eventually ae (show ∀ᶠ i in StageUltrafilter₃, Htpy (r i ^ 1 • 𝟙 (Y i)) ((0 : ∀ i, Y i ⟶ Y i) i) by simpa using h)

variable [IsLocalRing A] [IsNoetherianRing A] (l : Pat.IsLim StageUltrafilter₃ x) (ok : y.Ok) (full : S.Full)
include l ok full

theorem central {a} (m : a ∈ S.U) (𝒜) : Htpy ((x (∏ k, (y.δ k a).1) - 1) • 𝟙 (D.patchedFlagComplex x 𝒜 y)) 0 := by
  rw [← x.map_one, ← x.map_sub]
  refine homotopic_zero_patF_smul (R := R) (factorsThroughGerm_of_isLim l) _ ?_
  filter_upwards [D.mem_contributionIdeal ok full (fun _ => .univ) m] with i h
  rw [show S.torusElementOfFamily (fun _ => .univ) a = fun _ : Fin N => a from funext fun _ => by simp [Fld.Lev.torusElementOfFamily]] at h
  exact central_stage D (D.isChar ok i) (𝒜 i.2) (h (fun _ => .range N) (funext fun _ => Finset.filter_true_of_mem fun j _ => Finset.mem_range.2 j.2))

attribute [local irreducible] patchingFunctor tot
variable [NeZero n] [NeZero n'] (nb : y.Numbered) (sum : n + n' = N) (s : Bool)
include nb sum

theorem blk {B : Sh.Blk N M D.K} {o m c : ℕ} (ho : ∀ v, B.o v = o) (le : B.V ⊆ wild p _) {π : Tower M D.K R} (h : IsTower B.V π) (sl : IsSlope p B.V (p ^ c) π) (ι : Fin m → Fin N)
    (side : (o + M ≤ n ∧ n' = m ∧ ∀ i, (ι i).1 = n + i) ∨ (n ≤ o ∧ o + M ≤ N) ∧ n = m ∧ ∀ i, (ι i).1 = i) :
    letI q : (D.bcx x (D.faces n n' S {s}) y B).obj π ⟶ (D.bcx x (D.faces n n' S ∅) y B).obj π := (patchRes _ _ x _ (D.faces_mono (Set.empty_subset {s}))).app π
    (∀ j, IsSplitEpi (q.f j)) ∧ Perf (p * x y.disc) (kernel q) ∧ ∀ a ∈ S.U, Kills (p * x y.disc) (x (∏ i, (y.δ (ι i) a).1) - 1) (kernel q) := by
  subst sum
  obtain ⟨y₁, y₂, su, o₁, o₂⟩ := ok.exists_sum nb
  obtain ⟨t, w⟩ := h.within
  have ae := factorsThroughGerm_of_isLim l
  have ab {k} (y : Datum k (StageRingProduct R) S) (B) : Above t ((D.bcx x ⊥ y B).obj π) := fun j l _ =>
    have : Subsingleton (((D.bcx x ⊥ y B).obj π).X j) := patch_above _ _ _ _ _ (fun i k (_ : k > (t : ℤ)) => w i k (by omega)) j l
    this.elim _ _
  obtain ⟨lt, rfl, v⟩ | ⟨lt, rfl, v⟩ := side
  · obtain rfl : ι = Fin.natAdd n := funext fun i => Fin.ext (v i)
    let B' : Sh.Blk n M D.K := ⟨B.V, fun _ => o, fun _ => lt⟩
    obtain ⟨e, k⟩ := D.face_left l ok o₁ o₂ su s le h sl (B' := B') rfl fun v _ => ho v
    refine ⟨k.split, perf_face k.cone (ab _ _) (above_ocx_bot D t) (perf_sum su (.inl (D.perf_bcx_of_isSlope (B := B') o₁ ae (.inl rfl) su.nb₁ le h sl)))
      (perf_sum su (.inr (D.betti_and_perf_ocx o₂ ae (.inl rfl) su.nb₂).2)), fun a m => kills_face k.cone (.inr ?_)⟩
    simpa only [su.δ, Fin.append_right] using central D l o₂ full m ⊥
  · obtain rfl : ι = Fin.castAdd n' := funext fun i => Fin.ext (v i)
    let B' : Sh.Blk n' M D.K := ⟨B.V, fun _ => o - n, fun _ => by omega⟩
    obtain ⟨e, k⟩ := D.face_right l ok o₁ o₂ su s le h sl (B' := B') rfl fun v _ => (ho v).trans (Nat.add_sub_cancel' lt.1).symm
    refine ⟨k.split, perf_face k.cone (above_ocx_bot D t) (ab _ _) (perf_sum su (.inl (D.betti_and_perf_ocx o₁ ae (.inl rfl) su.nb₁).2))
      (perf_sum su (.inr (D.perf_bcx_of_isSlope (B := B') o₂ ae (.inl rfl) su.nb₂ le h sl))), fun a m => kills_face k.cone (.inl ?_)⟩
    simpa only [su.δ, Fin.append_left] using central D l o₁ full m ⊥

open IsLocalRing in
theorem ord {C : Type} [CommRing C] [IsLocalRing C] (f : A →+* C) (d : (residue C).comp f (x y.disc) ≠ 0)
    (h : ∀ J, S.Contributes (y.torChr (((residue C).comp f).comp x)) J → ∃ b, J = faceFam S N n b) : Perf (p : C) (D.patchedFlagComplex (f.comp x) (D.faces n n' S {s}) y) := by
  subst sum
  obtain ⟨u, ne, dv, idle⟩ := y.exists_dvd_idle_of_not_contributes x _ d
  obtain ⟨y₁, y₂, su, o₁, o₂⟩ := ok.exists_sum nb
  obtain ⟨e, k⟩ := D.face_ord l ok o₁ o₂ su s
  have fin {k} {y : Datum k (StageRingProduct R) S} (ok : y.Ok) (nb : y.Numbered) := (D.betti_and_perf_ocx ok (factorsThroughGerm_of_isLim l) (.inl rfl) nb).2
  have dv := mul_dvd_mul_left (p : A) dv
  obtain ⟨ρ, B⟩ := perf_mid (CyclicPatchedModules.Compression₂.weakKer (OperatorProjectors.isSplit_ker k.split))
    (perf_dvd (perf_face k.cone (above_ocx_bot D 0) (above_ocx_bot D 0) (perf_sum su (.inl (fin o₁ su.nb₁))) (perf_sum su (.inr (fin o₂ su.nb₂)))) dv) <|
    (perf_dvd (fin ok nb) dv).imp fun ρ => (D.akin (𝒜' := ⊥) ok full l (D.faces_isSupp (n := n) (n' := n') ∅) (fun _ _ m _ _ => m) fun m I f c =>
      (h _ (by_contra fun z => c ((idle _ (D.isFamily_fam f m) z).imp fun _ e => ⟨e.1, e.2.mul_left _⟩))).elim fun _ e => D.mem_faces f e ∅).1 ρ
  refine perf_dvd ⟨ρ, betti_iso (B.coeff (tens f)) (ho.mapIso ((nonempty_patF_comp_tens_iso x f).some.app _))⟩ ?_
  rw [map_mul, map_natCast, (IsUnit.of_map (residue C) (f u) ne.isUnit).mul_right_dvd]

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.PerfectFace
