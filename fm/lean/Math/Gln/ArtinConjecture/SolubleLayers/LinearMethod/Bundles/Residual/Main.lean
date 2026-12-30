import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.ArtinFormalism
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.AnticyclotomicVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.SelmerSpaces
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.LeadingForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.PrimitiveTensor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.Isotropy
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.KidaLayer
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.KuriharaParity
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Axis
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr
open Charts Function
open Rep (Chain Indep GModel LModel)
open ArtinSoluble.R.Red (marksK baseFieldRows)
attribute [local instance] R.Moduli.isCompleteNoetherianLocal_iwasawa
open LagrangianSigns (br Suf)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} [X.Principal] {B : D.Layer} {Q : Finset D.Probe} {M : SliceTheory.Meas X} {b : Bool}
  {κ A : Type} [Field κ] [Algebra (Iwasawa X.Λbar D.Γ) κ] {F : Forms D.toR κ} {T T' : KuriharaNumbers.KuriharaLevel D.K} {y : D.Pt X.toSliceRing}

section
variable [CommRing A] {K : LimitField p} (ρ : MatRep K.toSubgroup (ZMod p) A) {Z Z' : Set (Place p)}

theorem eul_mem (N : Submonoid A) (h : ∀ w ∈ Z, ∀ φ : K.toSubgroup, w.IsFrob K φ → (1 - ρ φ).det ∈ N) : eul ρ Z ∈ N :=
  finprod_mem_induction (s := {v : MulAction.orbitRel.Quotient K.toSubgroup (Place p) | v.out ∈ Z}) (· ∈ N) N.one_mem (fun _ _ => N.mul_mem) fun v m => h _ m _ <| by
    have := Classical.epsilon_spec (v.out.exists_isFrob K)
    rwa [ArtinSoluble.Lines.inK, dif_pos this.1]

theorem eul_union (h : IsPrimeSet K Z) (h' : IsPrimeSet K Z') (d : Disjoint Z Z') : eul ρ (Z ∪ Z') = eul ρ Z * eul ρ Z' :=
  finprod_mem_union (d.preimage _) (System.finite_out h) (System.finite_out h')

variable (κ y) in
def units : Submonoid κ := y.asIdeal.primeCompl.map (algebraMap _ κ)

theorem det_mem (le : K ≤ D.K) {w} (n : w ∉ pPlaces p) (h : D.Harmless y w) {φ : D.GK} (f : w.IsFrob K φ) (e : ℤˣ) :
    (1 - ((e : ℤ) : κ) • (D.VΓ X.toSliceRing).base κ φ).det ∈ units κ y := by
  have := (R.Setting.harmless_iff le n f).1 h
  obtain rfl | rfl := Int.units_eq_one_or e
  · exact ⟨_, this.det_notMem (one_pow 2), by rw [RingHom.map_det, one_smul, map_sub, map_one, Units.val_one, Int.cast_one, one_smul]; rfl⟩
  · exact ⟨_, this.det_notMem neg_one_sq, by
      rw [RingHom.map_det, neg_one_smul, map_sub, map_one, map_neg, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul]; rfl⟩

theorem eulBar_eq (hM : M.Layers) (s : B.Safe) (h : IsPrimeSet B.U Z) (n : ∀ w ∈ Z, w ∉ X.level B) :
    algebraMap _ κ (M.eulBar s Z) = eul (R.Red.up B ((D.VΓ X.toSliceRing).base κ)) Z := by
  refine (((algebraMap (Iwasawa X.Λbar D.Γ) κ).comp (X.barAt B.le_K subset_rfl)).toMonoidHom.map_finprod_mem _ (System.finite_out h)).trans (finprod_mem_congr rfl fun v m => ?_)
  have f := Classical.epsilon_spec (v.out.exists_isFrob B.U)
  refine (congrArg (algebraMap (Iwasawa X.Λbar D.Γ) κ) (hM.barAt_euler s subset_rfl (n _ m) ⟨_, B.le_K f.1⟩ f)).trans ?_
  rw [ArtinSoluble.Lines.inK, dif_pos f.1, RingHom.map_det, map_sub, map_one]; rfl

theorem IsOdd.isPChar {η : B.Gal →* A} (o : IsOdd η) : SliceTheory.IsPChar η :=
  (SliceTheory.gal_split B).imp fun k ⟨_, h, _⟩ g => by rw [← map_pow, o]; rw [pow_right_comm, h]; simp

theorem tw_eq [Algebra κ A] (x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λbar κ) (η : B.Gal →* A) : tw x η = (x.map (algebraMap κ A)).mul (SliceTheory.ofGal B η) :=
  KuriharaNumbers.BoundaryTwist.mul_congr _ fun g m => by rw [SliceTheory.ofGal, dif_pos m, ArtinSoluble.Lines.inK, dif_pos]

theorem up_mul (x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λbar A) {η} (h : x.T.IsFin η) : up (x.mul η) = (up x).mul η := by
  have ch (x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λbar A) g : (up x).ch g = x.ch g :=
    congrArg x.f (((Edge.extends_spec _ (Ideal.Quotient.mk X.𝔓)).eq _).trans (by rw [Iwasawa.mapCoeff_of]))
  obtain ⟨c, k, l, e⟩ := KuriharaNumbers.BoundaryTwist.isMul h
  refine congrArg (KuriharaNumbers.BoundaryTwist.mk x.T) (KuriharaNumbers.BoundaryTwist.IsMul.eq (x := up x) ⟨fun g m => (ch (x.mul η) g).trans (ch x g ▸ c g m), k, l, fun a => ?_⟩).symm
  have := Edge.spec_map (Ideal.Quotient.mk X.𝔓) l a
  exact ((congrArg (x.mul η).f this).trans (e _)).trans (congrArg x.f this).symm

theorem chain_map {A' A'' : Type} [CommRing A'] [CommRing A''] (f : A →+* A') (g : A' →+* A'') (c : Chain K A (ZMod p)) : (c.map f).map g = c.map (g.comp f) :=
  Finsupp.ext fun _ => rfl
end

theorem exists_adm (B : D.Layer) : ∃ T : KuriharaNumbers.KuriharaLevel D.K, SliceTheory.blkLv B ⊥ ≤ T ∧ SliceTheory.IsRamifiedLevel B T ∧ (B.IsAnticyclotomic₂ → Adm B T.S) := by
  obtain ⟨-, -, w, n, g, -⟩ := R.Nine.exists_separating_frob D.toR
  let T : KuriharaNumbers.KuriharaLevel D.K := ⟨_, (SliceTheory.blkLv B ⊥).level.union (w.isPrimeSet_prime D.K)⟩
  have r := (SliceTheory.blkLv_spec B ⊥).2
  have r : SliceTheory.IsRamifiedLevel B T := r.mono Set.subset_union_left (r.2.2.union fun _ ⟨_, k, e⟩ _ => e ▸ (R.Setting.good_smul (D := D.toR) (D.basicData_Kc_le_F (D.setting_le_conjugationFixedField k))).2 g)
  exact ⟨T, Set.subset_union_left, r, fun a => ⟨a, T.level, fun _ m => r.1 (.inr m), ⟨w, .inr (System.mem_prime_iff.2 rfl), n ∘ .inl⟩, fun w m => r.2.2 w m.1 m.2, r.2.1⟩⟩

irreducible_def lev (B : D.Layer) : KuriharaNumbers.KuriharaLevel D.K := (exists_adm B).choose
theorem lev_spec (B : D.Layer) : SliceTheory.blkLv B ⊥ ≤ lev B ∧ SliceTheory.IsRamifiedLevel B (lev B) ∧ (B.IsAnticyclotomic₂ → Adm B (lev B).S) := lev_def B ▸ (exists_adm B).choose_spec
theorem adm (a : B.IsAnticyclotomic₂) : Adm B (lev B).S := (lev_spec B).2.2 a

variable (M F) in
structure Join where
  f : ∀ T : KuriharaNumbers.KuriharaLevel D.K, KuriharaNumbers.Rg D.B X.Λbar T →+* κ
  low : ∀ {T T'} (h : T ≤ T'), f T' = (f T).comp (KuriharaNumbers.lower h)
  gauss : ∀ T, IsGauss ⟨T, f T⟩
  blk : ∀ {B : D.Layer} (A : Type) [CommRing A] [Algebra κ A] {η : B.Gal →* A}, IsOdd η → ∀ t b, ∃ e, ∀ Q, B.Splits Q → ∀ J,
    (M.baseFieldSystem t b).lead (up (tw ⟨_, f (lev B)⟩ η)) (marksK Q) J = e * num F (br A B b * η) t J
  more : ∀ {B Q Q'}, Suf X.toSliceRing B Q → Suf X.toSliceRing B Q' → ∀ (le : Q' ⊆ Q) b t J, num F (br κ B b) t J ≠ 0 → num F (br κ B b) t (J.image (LagrangianSigns.inc le)) ≠ 0
  lay : ∀ {B : D.Layer} {Q}, B.IsAnticyclotomic₂ → B.Splits Q → ∃ (m : ℕ) (b : Bool → κ) (u : Iwasawa X.Λbar D.Γ), Fintype.card B.Gal = 2 * m ∧ IsUnit u ∧
    b true * b false = algebraMap _ κ u ∧ ∀ t (x : Q → κ), eul (R.Red.up B ((D.VΓ X.toSliceRing).base κ)) ((lev B).S \ X.level B) * ∑ J, F.lay B Q t J * ∏ z ∈ J, x z.1 =
      b t * (∏ c, ∑ J, (M.baseFieldSystem t c).lead (up ⟨_, f (lev B)⟩) (marksK Q) J * ∏ z ∈ J, x z) ^ m
  par : ∀ {B : D.Layer} {Q t}, B.IsAnticyclotomic₂ → B.Splits Q → F.lay B Q t ≠ 0 → ∀ (A : Type) [CommRing A] [Algebra κ A] (η : B.Gal →* A) (J J' : Finset Q),
    Odd (J.card + J'.card) → num F η t J * num F η t J' = 0

theorem tw_one (x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λbar κ) : tw x (1 : B.Gal →* κ) = x := KuriharaNumbers.BoundaryTwist.mul_one x

theorem ne_zero_of_mul_eq_unit {b : Bool → κ} {u : Iwasawa X.Λbar D.Γ} (h : IsUnit u) (e : b true * b false = algebraMap _ κ u) : ∀ t, b t ≠ 0 :=
  Bool.forall_bool.2 (mul_ne_zero_iff.1 (e ▸ (h.map _).ne_zero)).symm

namespace Join
variable (H : Join M F) (G : ∀ b, Gal M b) (hM : M.Layers)

include H in
theorem inj : Injective (algebraMap (Iwasawa X.Λbar D.Γ) κ) := (H.gauss (lev ⊤)).inj

include H in
theorem ne {x} : x ∈ units κ y → x ≠ 0 := fun ⟨_, m, e⟩ => e ▸ (map_ne_zero_iff _ H.inj).2 fun z => m (z ▸ y.asIdeal.zero_mem)

abbrev selmerSpaceAt (T : KuriharaNumbers.KuriharaLevel D.K) (A : ArtinianLocalAlgebra X.toSliceRing κ) (η : B.Gal →* A.A) (b t : Bool) (Q) :=
  sp X.toSliceRing Q T.S (br _ B b * η) fun i => cyc (G b) (tw ⟨T, H.f T⟩ η) (t, i)

variable {A A' : ArtinianLocalAlgebra X.toSliceRing κ} {B' : D.Layer} {η : B.Gal →* A.A} {η' : B'.Gal →* A'.A} {t : Bool}

theorem map_le (a : Adm B T.S) (a' : Adm B' T'.S) (s : Suf X.toSliceRing B Q) (le : T' ≤ T) (o : IsOdd η) (o' : IsOdd η') (f : A.A →ₐ[κ] A'.A)
    (e : ∀ g, f (η (B.toGal g)) = η' (B'.toGal g)) {v} (h : v ∈ H.selmerSpaceAt G T A η b t Q) : f ∘ v ∈ H.selmerSpaceAt G T' A' η' b t Q := by
  have k : (tw ⟨T, H.f T⟩ η).map f.toRingHom = (((KuriharaNumbers.BoundaryTwist.mk T' (H.f T')).map (algebraMap κ _)).mul (SliceTheory.ofGal B' η')).raise le := by
    rw [tw_eq, KuriharaNumbers.BoundaryTwist.mul_map (o.isPChar.isFin a.unram), KuriharaNumbers.BoundaryTwist.mul_raise (x := KuriharaNumbers.BoundaryTwist.map ⟨T', H.f T'⟩ _) (o'.isPChar.isFin a'.unram) le, H.low le,
      KuriharaNumbers.BoundaryTwist.mul_congr (η' := SliceTheory.ofGal B' η') _ fun g m => by simpa [SliceTheory.ofGal, m] using e _]
    exact congrArg (fun g => KuriharaNumbers.BoundaryTwist.mul ⟨T, g⟩ _) (RingHom.ext fun _ => f.commutes _)
  have k i : (cyc (G b) (tw ⟨T, H.f T⟩ η) i).map f.toRingHom = cyc (G b) (tw ⟨T', H.f T'⟩ η') i := by
    refine ((chain_map ..).trans (congrArg (cyc (G b) · i) k)).trans ?_
    rw [tw_eq]
    exact (chain_map ..).symm.trans (congrArg _ ((G b).lower T'.S T.S le i))
  simpa only [k] using map_mem H.inj a s f a' le (η := br _ B b * η) (η' := br _ B' b * η') (fun g => by cases b <;> simp [e]) h

include hM

theorem map (a : Adm B T.S) (a' : Adm B' T'.S) (s : Suf X.toSliceRing B Q) (o : IsOdd η) (o' : IsOdd η') (f : A.A →ₐ[κ] A'.A)
    (e : ∀ g, f (η (B.toGal g)) = η' (B'.toGal g)) (v) (h : v ∈ H.selmerSpaceAt G T A η b t Q) : f ∘ v ∈ H.selmerSpaceAt G T' A' η' b t Q := by
  obtain ⟨U, l, l', u⟩ : ∃ U, T ≤ U ∧ T' ≤ U ∧ Adm B U.S := ⟨T ⊔ T', le_sup_left, le_sup_right, a.anti, (T ⊔ T').level, fun _ m => .inl (a.R m),
    a.tame.imp fun _ m => ⟨.inl m.1, m.2⟩, fun w m => m.1.elim (a.good w ⟨·, m.2⟩) (a'.good w ⟨·, m.2⟩), fun w n => a.unram w (n ∘ .inl)⟩
  have fr {T : KuriharaNumbers.KuriharaLevel D.K} (a : Adm B T.S) :=
    exists_frame H.inj a s (indep_cyc (G b) (H.gauss T) a o) t (lead_eq_num (G b) (H.gauss T) a o hM t s.splits).choose
  obtain ⟨N, -, n, -⟩ := fr a
  obtain ⟨N', -, n', ⟨k, un⟩, -⟩ := fr u
  obtain ⟨P, rfl⟩ := colSpan_le_iff.1 fun v m => n.ge (H.map_le G u a s l o o (.id _ _) (fun _ => rfl) (n'.le m))
  rw [pluckerVector₂_mul] at un
  exact H.map_le G u a' s l' o o' f e (n'.le ((colSpan_mul N (isUnit_of_mul_isUnit_left un)).ge (n.ge h)))

variable [Infinite κ]
include G

theorem lead_ne (a : B.IsAnticyclotomic₂) (s : B.Splits Q) (t b) : ∃ Q' ⊇ Q, B.Splits Q' ∧ ∀ Q'' ⊇ Q', B.Splits Q'' →
    ∃ J, (M.baseFieldSystem t b).lead (up ⟨_, H.f (lev B)⟩) (marksK Q'') J ≠ 0 := by
  obtain ⟨Q', l, s', h⟩ := exists_chart H.inj (adm a) (indep_cyc (A := κ) (G b) (H.gauss _) (adm a) isOdd_one) t s
  refine ⟨Q', l, s', fun Q l s => ?_⟩
  obtain ⟨N, u, e⟩ := lead_eq_num (A := κ) (G b) (H.gauss _) (adm a) isOdd_one hM t s
  rw [← tw_one (B := B) ⟨_, H.f (lev B)⟩]
  exact (ne_iff.1 (h Q l s N)).imp fun J n => (e J).trans_ne (mul_ne_zero u.ne_zero n)

theorem exists_splits_lay_ne_zero (H : Join M F) (a : B.IsAnticyclotomic₂) (s : B.Splits Q) (t) : ∃ Q' ⊇ Q, B.Splits Q' ∧ F.lay B Q' t ≠ 0 ∧
    eul (R.Red.up B ((D.VΓ X.toSliceRing).base κ)) ((lev B).S \ X.level B) ≠ 0 := by
  obtain ⟨Q₁, l₁, s₁, h₁⟩ := H.lead_ne G hM a s t false
  obtain ⟨Q₂, l₂, s₂, h₂⟩ := H.lead_ne G hM a s₁ t true
  obtain ⟨x, -, n⟩ := exists_slopes (fun _ => True) (fun b => (M.baseFieldSystem t b).lead (up ⟨_, H.f (lev B)⟩) (marksK Q₂))
    (by simpa using ⟨h₁ _ l₂ s₂, h₂ _ subset_rfl s₂⟩)
  obtain ⟨m, β, u, -, hu, e, h⟩ := H.lay a s₂
  have := mul_ne_zero_iff.1 ((h t x).trans_ne (mul_ne_zero (ne_zero_of_mul_eq_unit hu e t) (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun b _ => n b))))
  exact ⟨Q₂, subset_trans l₁ l₂, s₂, fun z => this.2 (by simp [z]), this.1⟩

theorem blk_one (a : B.IsAnticyclotomic₂) (s : B.Splits Q) (t b) : ∃ e ≠ 0, ∀ J, (M.baseFieldSystem t b).lead (up ⟨_, H.f (lev B)⟩) (marksK Q) J = e * num F (br κ B b) t J := by
  obtain ⟨e, h⟩ := H.blk (B := B) κ isOdd_one t b
  rw [tw_one, mul_one (br κ B b)] at h
  obtain ⟨Q', -, s', n⟩ := H.lead_ne G hM a s t b
  exact ⟨e, (n _ subset_rfl s').elim fun J n => left_ne_zero_of_mul ((h _ s' J).symm.trans_ne n), h Q s⟩

def blocks : Blocks X.toSliceRing F where
  sp {B} := H.selmerSpaceAt G (lev B)
  frame a s A η o b t := by
    obtain ⟨N, u, e⟩ := lead_eq_num (G b) (H.gauss _) (adm a) o hM t s.splits
    obtain ⟨P, v, sp, un, h⟩ := exists_frame H.inj (adm a) s (indep_cyc (G b) (H.gauss _) (adm a) o) t N
    obtain ⟨c, k⟩ := H.blk _ o t b
    refine ⟨P, (u * v)⁻¹ * c, sp, un, fun J => ?_⟩
    rw [mul_assoc, Units.eq_inv_mul_iff_mul_eq, Units.val_mul, mul_assoc, ← h]
    exact (e J).symm.trans (k _ s.splits J)
  iso a s A η o b t := iso H.inj (adm a) (indep_cyc (G b) (H.gauss _) (adm a) o) t (fun Q s => by
    obtain ⟨Q', l, s', n, -⟩ := H.exists_splits_lay_ne_zero G hM a s t
    obtain ⟨N, u, e⟩ := lead_eq_num (G b) (H.gauss _) (adm a) o hM t s'
    obtain ⟨c, k⟩ := H.blk _ o t b
    refine ⟨Q', l, s', N, fun J J' odd => (u * u).mul_right_eq_zero.1 ?_⟩
    have e J := (e J).symm.trans (k _ s' J)
    rw [Units.val_mul, mul_mul_mul_comm, e, e, mul_mul_mul_comm, H.par a s' n _ _ _ _ odd, mul_zero]) s
  res a s A η o b v θ := ⟨fun t h => res_mem H.inj (adm a) s h θ, fun h => res_mem_strict H.inj (adm a) s (indep_cyc (G b) (H.gauss _) (adm a) o) h θ⟩
  drop a s A η o b t _ le v := drop_mem H.inj (adm a) s le
  map a s A η o b t _ le A' η' o' := H.map G hM (adm a) (adm (a.mono le)) s o o'
  rank s := ⟨LagrangianSigns.finrank_true H.inj s, finrank_flags H.inj s⟩
  more := H.more
  lay a s t m hm := by
    obtain ⟨k, β, u, hk, hu, e, h⟩ := H.lay a s.splits
    obtain rfl : k = m := by omega
    obtain ⟨-, -, -, -, n⟩ := H.exists_splits_lay_ne_zero G hM a s.splits t
    choose c c0 hc using H.blk_one G hM a s.splits t
    refine ⟨β t * (∏ b, c b) ^ k / _, div_ne_zero (by simp [c0, ne_zero_of_mul_eq_unit hu e]) n, fun x => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff n, mul_comm, h]
    simp only [hc, mul_assoc, ← Finset.mul_sum, Finset.prod_mul_distrib, mul_pow]

theorem prim [CharP κ p] (a : B.IsAnticyclotomic₂) (cl : B.Clean X.n ∨ D.R ⊆ R.Cube.harmlessSet y) (sy : B.Sufficient y Q) {w : Pair (B.Places Q) κ}
    (h : (H.blocks G hM).IsSelmerVectorPair w) : Prim y B.r w := by
  have s : Suf X.toSliceRing B Q := sy.anti bot_le
  have sp b t : (H.blocks G hM).sp ⟨κ⟩ (1 : B.Gal →* κ) b t Q = sp X.toSliceRing Q (lev B).S (br κ B b) fun i => cyc (G b) ⟨_, H.f (lev B)⟩ (t, i) :=
    congrArg₂ (fun η x => sp X.toSliceRing Q (lev B).S η fun i => cyc (G b) x (t, i)) (mul_one (br κ B b)) (tw_one ⟨_, H.f (lev B)⟩)
  generalize H.blocks G hM = K at h sp
  have ex b t : ∃ v : (Q → Q ⊕ Q) → κ, IsPluckerVector v ∧ (∃ J, v (sel J) ≠ 0) ∧ space v = K.sp ⟨κ⟩ (1 : B.Gal →* κ) b t Q ∧
      ∀ J, eul (rep X.toSliceRing (br κ B b)) ((lev B).S \ pPlaces p) * v (sel J) = (M.baseFieldSystem t b).lead (up ⟨_, H.f (lev B)⟩) (marksK Q) J := by
    obtain ⟨N, (u : κ), e, hu, eq, J, n⟩ := K.frame' a s ⟨κ⟩ isOdd_one b t
    obtain ⟨c, c0, hc⟩ := H.blk_one G hM a s.splits t b
    have z := H.ne (eul_mem (rep X.toSliceRing (br κ B b)) _ fun w m φ f => det_mem le_rfl m.2 (R.Setting.harmless_bot.2 ((adm a).good w m)) f _ : eul _ ((lev B).S \ pPlaces p) ∈ _)
    have u0 : u ≠ 0 := hu.ne_zero
    have k := div_ne_zero c0 (mul_ne_zero z u0)
    have n : IsUnit (pluckerVector₂ N (sel J)) := eq J ▸ hu.mul n
    refine ⟨_, (isPlucker_pluckerVector₂ N).smul _, ⟨J, mul_ne_zero k n.ne_zero⟩, (space_smul_pluckerVector₂ k.isUnit n).trans e, fun J => ?_⟩
    rw [hc, Pi.smul_apply, eq, mul_one (br κ B b), smul_eq_mul]; dsimp only; field_simp
  choose v pl ne hv eq using ex
  obtain ⟨m, β, u, hm, hu, bal, e⟩ := H.lay a s.splits
  have lv : IsLevel D.K (X.level B) := by unfold R.Slice.level; split_ifs; exacts [isLevel_pPlaces _, D.isGoodModulus_basePlaces.toIsLevel]
  have hl : X.level B ⊆ R.Cube.harmlessSet y := cl.elim (fun c => by simp [R.Slice.level, c, R.Cube.harmlessSet]) fun c =>
    (X.level_subset B).trans (Set.union_subset Set.subset_union_left c)
  obtain ⟨r, hr, er⟩ := eul_mem (Z := X.level B \ pPlaces p) (R.Red.up B ((D.VΓ X.toSliceRing).base κ)) (units κ y) fun w m φ f => by
    have := det_mem (κ := κ) (φ := ⟨φ, B.le_K φ.2⟩) B.le_K m.2 ((hl m.1).resolve_left m.2) f 1
    rwa [Units.val_one, Int.cast_one, one_smul] at this
  refine prim_layer (β := fun t => algebraMap _ κ r * β t) H.inj (adm a) sy h.vec (h.flag_eq a s SliceTheory.gal_split)
    (fun t g u m => h.mem.2 fun A η o b => by rw [LagrangianSigns.proj_tr]; exact Submodule.smul_mem _ _ (h.mem.1 m A η o b)) pl
    (fun t => (exists_slopes (fun _ => True) (fun b J => v b t (sel J)) fun b => by simpa using ne b t).imp fun _ => And.right)
    (fun b t => (hv b t).trans (h.eig a s SliceTheory.gal_split b t))
    (fun b => prim_branch hM (G b) (H.gauss _) (adm a) sy (pl b) (ne b) (fun t => (hv b t).trans (sp b t)) (eq b))
    ⟨1, y.asIdeal.primeCompl.one_mem, _, mul_mem (a := u) (y.asIdeal.notMem_of_isUnit hu) (mul_mem hr hr), by simp only [map_mul, map_one, ← bal]; ring⟩ hm fun t x => ?_
  have := e t x
  simp only [← eq, mul_assoc, ← Finset.mul_sum] at this
  rw [h.scale, mul_assoc]
  refine .trans ?_ (congrArg _ this)
  rw [er, mul_left_comm, ← mul_assoc, ← eul_union _ (((lev B).level.toIsPrimeSet.diff lv.stable).mono B.le_K) ((lv.toIsPrimeSet.diff (isLevel_pPlaces _).stable).mono B.le_K)
    (Set.disjoint_left.2 fun _ a b => a.2 b.1), Set.diff_union_diff_cancel ((X.level_subset B).trans (Set.union_subset (lev B).level.pPlaces_subset (adm a).R)) (X.subset_level B)]

end Join

variable (hM : M.Layers) {K : Type} [Field K] [IsAlgClosed K] {j : (⊥ : Lev D).edge.𝔸 X.Λ →+* K} (hj : Injective j) {lam : ℤ_[p]ˣ} {w : Lifts D.toR K}
  (sol : ∀ (L : D.Layer) Q, L.Safe → L.Splits Q → Solves L Q ((hM.tower.F ⊥).map j) lam w) (inj : Injective (algebraMap (Iwasawa X.Λbar D.Γ) κ))
  (g : (⊥ : Lev D).edge.𝔸 X.Λbar →+* κ) (hg : ∀ a : Iwasawa X.Λbar (D.T (⊥ : Lev D).S), g (algebraMap _ _ a) = algebraMap (Iwasawa X.Λbar D.Γ) κ a)
  (ψ : (⊥ : Lev D).edge.𝔸 X.Λ →+* κ) (eψ : ∀ a, ψ a = g (Edge.spec _ (Ideal.Quotient.mk X.𝔓) a))

theorem num_eq [CommRing A] [Algebra κ A] {η : B.Gal →* A} (o : IsOdd η) (s : B.Splits Q) (t b J) : num ((hM.tower.F ⊥).map ψ) (br A B b * η) t J =
    (M.baseFieldSystem t b).lead (((SliceTheory.gaussTw ψ (SliceTheory.blkLv B ⊥)).map (algebraMap κ A)).mul (SliceTheory.ofGal B η)) (marksK Q) J := by
  have mm {C : Type} [CommRing C] (x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λ C) (i : C →+* κ) (j : κ →+* A) : x.map (j.comp i) = (x.map i).map j := rfl
  have := hM.blkForm_eq s ((algebraMap κ A).comp ψ) o.isPChar t b J
  rw [mm] at this
  exact (Finset.sum_congr rfl fun g _ => congrArg (_ * ·) (mul_comm _ _)).trans this

theorem lead_lev [CommRing A] [Algebra κ A] {η : B.Gal →* A} (o : IsOdd η) (t b) : ∃ e, ∀ Q, B.Splits Q → ∀ J,
    (M.baseFieldSystem t b).lead (((SliceTheory.gaussTw ψ (lev B)).map (algebraMap κ A)).mul (SliceTheory.ofGal B η)) (marksK Q) J = e * num ((hM.tower.F ⊥).map ψ) (br A B b * η) t J := by
  have k {C : Type} [CommRing C] (x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λ C) (i : C →+* κ) (r : SliceTheory.IsRamifiedLevel B x.T) (one : ∀ q : D.Probe, x.ch q.φ = 1) (le : x.T ≤ lev B) :
      ∃ e, ∀ Q, B.Splits Q → ∀ J, (M.baseFieldSystem t b).lead ((((x.raise le).map i).map (algebraMap κ A)).mul (SliceTheory.ofGal B η)) (marksK Q) J =
        e * (M.baseFieldSystem t b).lead (((x.map i).map (algebraMap κ A)).mul (SliceTheory.ofGal B η)) (marksK Q) J :=
    ⟨_, fun Q s J => (congrArg ((M.baseFieldSystem t b).lead · (marksK Q) J) (KuriharaNumbers.BoundaryTwist.mul_raise (x := (x.map i).map (algebraMap κ A)) (o.isPChar.isFin r.2.1) le)).symm.trans
      ((hM.baseFieldSystem_through_mul_ofGal s (x := (x.map i).map (algebraMap κ A)) r (fun q => (congrArg ((algebraMap κ A).comp i) (one q)).trans (map_one _)) t b o.isPChar).lead_raise le
        (fun q => (lev_spec B).2.1.2.2.probe q.1) J)⟩
  obtain ⟨e, h⟩ := k _ ψ (by exact (SliceTheory.blkLv_spec B ⊥).2) (SliceTheory.antiTw_ch_probe_eq_one (SliceTheory.blkLv_spec B ⊥).1) (lev_spec B).1
  exact ⟨e, fun Q s J => by rw [num_eq hM ψ o s, ← h Q s, SliceTheory.anti_raise]⟩

include inj hg eψ

theorem exists_gauss : ∃ f : ∀ T : KuriharaNumbers.KuriharaLevel D.K, KuriharaNumbers.Rg D.B X.Λbar T →+* κ, (∀ {T T'} (h : T ≤ T'), f T' = (f T).comp (KuriharaNumbers.lower h)) ∧
    ∀ T, IsGauss ⟨T, f T⟩ ∧ up ⟨T, f T⟩ = SliceTheory.gaussTw ψ T := by
  have sub (T : KuriharaNumbers.KuriharaLevel D.K) : (⊥ : Lev D).S ⊆ T.S := T.level.pPlaces_subset
  have hom T := SliceTheory.isHom_anti le_rfl (sub T)
  refine ⟨fun T => g.comp (Edge.map (hom T) (.id _)), fun {T T'} h => RingHom.ext fun a => ?_, fun T =>
    ⟨⟨inj, D.toTorus le_rfl (sub T), SliceTheory.toTorus_toCl₂ le_rfl (sub T), fun a => ?_⟩, congrArg (KuriharaNumbers.BoundaryTwist.mk T) (RingHom.ext fun a => ?_)⟩⟩
  · simp only [RingHom.comp_apply]
    exact congrArg g (L.Lead.map_map _ (hom T) (hom T') ((Surjective.forall (f := toCl D.K.toSubgroup T'.S) ((L.Lead.full D.K).pr_surjective₂ T'.lev)).2 fun x => by
      rw [SliceTheory.toTorus_toCl₂ le_rfl (sub T'), ← cl_coe, System.map_cl, cl_coe, SliceTheory.toTorus_toCl₂ le_rfl (sub T)]) a).symm
  · exact (congrArg g ((Edge.map_algebraMap (hom T) _ a).trans (by rw [Iwasawa.mapCoeff_id]))).trans (hg (Iwasawa.push _ (D.toTorus le_rfl (sub T)) a))
  · simp only [RingHom.comp_apply, eψ]; exact congrArg g (Edge.spec_map _ (hom T) a).symm

omit inj in
theorem hψ (a : Iwasawa X.Λ (D.T (⊥ : Lev D).S)) : ψ (algebraMap _ _ a) = algebraMap (Iwasawa X.Λbar D.Γ) κ (Iwasawa.mapCoeff D.Γ (Ideal.Quotient.mk X.𝔓) a) := by
  rw [eψ, (Edge.extends_spec _ _).eq]; exact hg _

theorem num_more {Q'} (s : Suf X.toSliceRing B Q) (s' : Suf X.toSliceRing B Q') (le : Q' ⊆ Q) (b t J) :
    num ((hM.tower.F ⊥).map ψ) (br κ B b) t J ≠ 0 → num ((hM.tower.F ⊥).map ψ) (br κ B b) t (J.image (LagrangianSigns.inc le)) ≠ 0 := by
  have th := hM.thru_gauss ψ s.splits (SliceTheory.blkLv_spec B ⊥).2 t b
  have co a : (SliceTheory.gaussTw ψ (SliceTheory.blkLv B ⊥)).coef a = algebraMap (Iwasawa X.Λbar D.Γ) κ (algebraMap _ _ (Ideal.Quotient.mk X.𝔓 a)) :=
    ((congrArg ψ (SliceTheory.anti_coef le_rfl (SliceTheory.blkLv_spec B ⊥).1 a)).trans (hψ g hg ψ eψ _)).trans (congrArg _ (Iwasawa.mapCoeff_algebraMap ..))
  rw [← mul_one (br κ B b), num_eq hM ψ isOdd_one s.splits, num_eq hM ψ isOdd_one s'.splits]
  generalize SliceTheory.gaussTw ψ (SliceTheory.blkLv B ⊥) = x at *
  rw [KuriharaNumbers.BoundaryTwist.mul_congr (η' := 1) _ (by simp [SliceTheory.ofGal]), KuriharaNumbers.BoundaryTwist.mul_one]
  have := th.lead_comp ⟨LagrangianSigns.inc le, fun _ _ e => Subtype.ext (Subtype.mk.inj e)⟩ J
  rw [Finset.map_eq_image, map_prod] at this
  refine fun n => this.trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun q _ => ?_) n)
  have := (hM.simple_iff_derivative _ _).1 (s.simple _ q.2)
  rw [Polynomial.derivative_map, Polynomial.eval_one_map] at this
  rw [co, map_ne_zero_iff _ inj, map_neg, map_neg, neg_ne_zero, hM.heckePolynomial_eq_of_testPlace t b q]; exact this

include hj sol

theorem nonempty_join : Nonempty (Join M ((hM.tower.F ⊥).map ψ)) := by
  obtain ⟨f, low, h⟩ := exists_gauss inj g hg ψ eψ
  have r (B : D.Layer) : SliceTheory.IsRamifiedLevel B (lev B) := (lev_spec B).2.1
  refine ⟨f, low, fun T => (h T).1, fun {B} A _ _ η o t b => ?_, num_more hM inj g hg ψ eψ, fun {B Q} a s => ?_, fun {B Q t} a s n A _ _ η J J' => ?_⟩
  · have k (x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λbar κ) : up (x.map (algebraMap κ A)) = (up x).map (algebraMap κ A) := rfl
    rw [tw_eq, up_mul _ (o.isPChar.isFin (r B).2.1), k, (h _).2]; exact lead_lev hM ψ o t b
  · have e : (SliceTheory.layerLevel X B ⊥).S = X.level B := Set.union_eq_right.2 (X.subset_level B)
    rw [(h _).2, ← e, ← eulBar_eq hM a.safe (((lev B).level.mono B.le_K).toIsPrimeSet.diff (SliceTheory.layerLevel X B ⊥).level.stable) fun _ m => m.2 ∘ .inr]
    exact hM.layerLeadingForm_slopes_eq_pow ψ (hψ g hg ψ eψ) a.safe inj s (r B)
  · have := (Iwasawa.aug X.Λ (D.T (⊥ : Lev D).S)).toRingHom.charZero
    have : CharZero K := charZero_of_injective_ringHom (f := j.comp (algebraMap (Iwasawa X.Λ (D.T (⊥ : Lev D).S)) _)) (hj.comp (Edge.algebraMap_injective _))
    generalize hM.tower.F ⊥ = F at *
    exact parity hj a (sol B Q a.safe s) (fun z => n (by ext; simp [z])) ((algebraMap κ A).comp ψ) η

theorem residual [Infinite κ] (G : ∀ b, Gal M b) : Residual X.toSliceRing X.n ((hM.tower.F ⊥).map ψ) := by
  obtain ⟨H⟩ := nonempty_join hM hj sol inj g hg ψ eψ
  have := charP_of_injective_algebraMap inj p
  obtain ⟨w, h⟩ := (H.blocks G hM).exists_true SliceTheory.gal_split
  exact ⟨fun _ c s m safe => hM.kida safe ψ (hψ g hg ψ eψ) inj c s.inU m, w, fun a s => (h a s).2, fun a c s => H.prim G hM a c s (h a (s.anti bot_le)).1⟩

end ArtinSoluble.L.LagrangianBundles.Tr
