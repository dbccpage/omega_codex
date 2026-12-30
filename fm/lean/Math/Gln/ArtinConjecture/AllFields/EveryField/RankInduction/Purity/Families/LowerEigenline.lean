import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.LineHeckePoint
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
open CategoryTheory IsLocalRing Gal Function ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W R B H : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S T : D.K.Lev} [CommRing R] [CommRing B] [CommRing H]
open Ex
seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild Sh.Num.ordWild Frame.cxR

section
variable {K : Type} [Field K] [Algebra B K] {G Ω Ω' L κ : Type*} {i : ℤ}

theorem Cones.value {X Y : ArtinAllFields.OperatorCalculus.Cx K} {𝔲} {a : G → (X ⟶ X)} {b : G → (Y ⟶ Y)} (h : Cones 𝔲 a b) (χ : FreeAlgebra K G →ₐ[K] K) (v') (l' : _ →ₗ[K] K) (oc : ∀ x, l' (ev b i x v') = χ x)
    {e v} {l : _ →ₗ[K] K} (one : l v = 1) (he : χ e = 1) (pr : ∀ z, ev a i e z = l z • v) (up : ∀ j > i, ev a j e = 0) (x) : l (ev a i x v) = χ x := by
  obtain ⟨n, z⟩ := h.nilpotent (i := i) (x := l (ev a i x v) • e - e * x * e) (fun j le => by
    obtain rfl | lt := eq_or_lt_of_le le
    exacts [LinearMap.ext fun z => by simp [pr, smul_smul, mul_comm], by simp [up j lt]]) i le_rfl
  have := congrArg l' (z v')
  rw [oc, map_zero, map_pow] at this
  simpa [he, sub_eq_zero] using eq_zero_of_pow_eq_zero this

def Poly {Y : ArtinAllFields.OperatorCalculus.Cx B} (a : G → (Y ⟶ Y)) (t : G → K) (f : Y ⟶ Y) (c : K) : Prop := ∃ x, (∀ j, ev a j x = hm j f) ∧ FreeAlgebra.lift B t x = c

variable {Y : OrdinaryComplexParts B Ω} {a : G → (Y.X ⟶ Y.X)} {t : G → K}

theorem Poly.act {θ : Ω → K} {e : Ω →₀ B} (h : ∀ T ∈ e.support, Poly a t (Y.op T) (θ T)) : Poly a t (Y.act e) (∑ T ∈ e.support, e T • θ T) := by
  choose! x h k using h
  exact ⟨∑ T ∈ e.support, e T • x T, by simp +contextual only [homologyMap_act, map_sum, map_smul, h, k, implies_true, and_self]⟩

def lo (Y : OrdinaryComplexParts B Ω) (X : L → Ω) (h : κ → Ω) (s : κ → ℕ) (c : κ → B) : L ⊕ κ → (Y.X ⟶ Y.X) :=
  Sum.elim (fun l => Y.op (X l)) fun k => (-1 : B) ^ s k • Y.op (h k) - ((-1) ^ s k * c k) • 𝟙 _
def hi (κ) (Y : OrdinaryComplexParts B Ω) (X : L → Ω) : L ⊕ κ → (Y.X ⟶ Y.X) := Sum.elim (fun l => Y.op (X l)) 0

variable {X : L → Ω} {h : κ → Ω} {s : κ → ℕ} {c : κ → B}

theorem hm_lo_inr (k z) : hm i (lo Y X h s c (.inr k)) z = (-1 : B) ^ s k • (hm i (Y.op (h k)) z - c k • z) := by simp [lo, homologyMap_sub₃, homologyMap_smul₆, smul_sub, smul_smul]

theorem Poly.new (t : L → K) (k) : Poly (lo Y X h s c) (Sum.elim t 0) (Y.op (h k)) (algebraMap B K (c k)) :=
  ⟨(-1 : B) ^ s k • .ι B (.inr k) + algebraMap B _ (c k), fun j => LinearMap.ext (by simp [hm_lo_inr, smul_smul, ← mul_pow]), by simp⟩

theorem Poly.old (t : L → K) (l) : Poly (lo Y X h s c) (Sum.elim t 0) (Y.op (X l)) (t l) := ⟨.ι _ (.inl l), by simp [lo]⟩
theorem Poly.hi (t : L → K) (l) : Poly (hi κ Y X) (Sum.elim t 0) (Y.op (X l)) (t l) := ⟨.ι _ (.inl l), by simp [PurityFamilies.hi]⟩

theorem noeth_perf [IsNoetherianRing B] {u : B} (un : IsUnit u) (h : Sh.Perf u Y.X) (j) : IsNoetherian B (Y.X.homology j) := by
  obtain ⟨r, h⟩ := h
  obtain ⟨k, v, o, h⟩ := h j
  exact noeth_of (r := r j) ⟨v * u ^ k, o.mul (un.pow k), by simpa only [mul_smul, HomologicalComplex.smul_f_apply] using h⟩

theorem sum_val (l : _ →ₗ[B] B) (v e) : l (hm i (Y.act e) v) = ∑ T ∈ e.support, e T • l (hm i (Y.op T) v) := by simp [homologyMap_act]

theorem Cones.lower [IsLocalRing B] {Z : ArtinAllFields.OperatorCalculus.Cx B} {b : L ⊕ κ → (Z ⟶ Z)} (C : Cones (Set.range .inr) (lo Y X h s c) b) (fin : ∀ j, IsNoetherian B (Y.X.homology j))
    {t : L → ResidueField B} {E u} (P : Poly b (Sum.elim t 0) E u) (ne : u ≠ 0) (up : ∀ z, hm (i + 1) E z = 0) (v) (l : _ →ₗ[B] B) (el : ∀ k z, l (hm i (Y.op (h k)) z) = c k * l z)
    (val : ∀ x, algebraMap B _ (l (ev (lo Y X h s c) i x v)) = FreeAlgebra.lift B (Sum.elim t 0) x) :
    ∃ (v' : _) (l' : _ →ₗ[B] B), IsUnit (l' (hm i E v')) ∧ ∀ g (r : B), hm i (Y.op (X g)) v = r • v → hm i (b (.inl g)) v' = r • v' := by
  obtain ⟨x, e, rfl⟩ := P
  obtain ⟨f, y, l', q, ny, -, k⟩ := C.extend fin (FreeAlgebra.lift B (Sum.elim t 0)).toRingHom (by simp) l (by simp [hm_lo_inr, el]) (x := x) ne (by rwa [e])
  refine ⟨f v, l', (residue_ne_zero_iff_isUnit _).1 ?_, fun g r e => by rw [← q, ← map_smul, ← e]; rfl⟩
  rw [← e, ← q.ev, k, ← Module.End.mul_apply, ← map_mul]
  exact ((val _).trans (map_mul ..)).trans_ne (mul_ne_zero ny ne)

variable [Ring Ω]

def Mult (Y : OrdinaryComplexParts B Ω) : Prop := ∀ i z, hm i (Y.op 1) z = z ∧ ∀ T U, hm i (Y.op T) (hm i (Y.op U) z) = hm i (Y.op (T * U)) z

theorem hi_val (m : Mult Y) (P : Subring Ω) (mem : ∀ l, X l ∈ P) {θ : Ω → B} (one : θ 1 = 1) (mul : ∀ T ∈ P, ∀ U ∈ P, θ (T * U) = θ T * θ U) (v) (l : _ →ₗ[B] B)
    (e : ∀ T, l (hm i (Y.op T) v) = θ T) (x) : l (ev (hi κ Y X) i x v) = FreeAlgebra.lift B (Sum.elim (fun l => θ (X l)) 0) x := by
  suffices ∀ z c, (∀ T ∈ P, l (hm i (Y.op T) z) = θ T * c) → ∀ T ∈ P, l (hm i (Y.op T) (ev (hi κ Y X) i x z)) = θ T * (FreeAlgebra.lift B (Sum.elim (fun l => θ (X l)) 0) x * c) by
    simpa [(m _ _).1, one] using this v 1 (by simp [e]) 1 (one_mem _)
  induction x with intro z c k T mT
  | grade0 r => simp [k T mT, mul_left_comm]
  | grade1 g => cases g <;> simp [hi, (m _ _).2, k _ (mul_mem mT (mem _)), mul T mT _ (mem _), mul_assoc]
  | mul _ _ a b => simpa [mul_assoc] using a _ _ (b z c k) T mT
  | add _ _ a b => simp [a z c k T mT, b z c k T mT, add_mul, mul_add]

theorem lo_val {Y' : OrdinaryComplexParts K Ω} {t : L ⊕ κ → K} (m : Mult Y) (m' : Mult Y') (v v') (l : _ →ₗ[B] B) (l' : _ →ₗ[K] K) (e : ∀ T, algebraMap B K (l (hm i (Y.op T) v)) = l' (hm i (Y'.op T) v'))
    (H : ∀ x, l' (ev (lo Y' X h s fun k => algebraMap B K (c k)) i x v') = FreeAlgebra.lift K t x) (x) : algebraMap B K (l (ev (lo Y X h s c) i x v)) = FreeAlgebra.lift B t x := by
  let r (z z') := ∀ T, algebraMap B K (l (hm i (Y.op T) z)) = l' (hm i (Y'.op T) z')
  suffices ∃ y, FreeAlgebra.lift K t y = FreeAlgebra.lift B t x ∧ ∀ z z', r z z' → r (ev (lo Y X h s c) i x z) (ev (lo Y' X h s fun k => algebraMap B K (c k)) i y z') by
    obtain ⟨y, a, b⟩ := this; simpa only [(m _ _).1, (m' _ _).1, H, a] using b v v' e 1
  induction x with
  | grade0 r => exact ⟨algebraMap K _ (algebraMap B K r), by simp, fun z z' k T => by simp [k T]⟩
  | grade1 g => exact ⟨.ι _ g, by simp, fun z z' k T => by cases g <;> simp [lo, homologyMap_sub₃, homologyMap_smul₆, (m _ _).2, (m' _ _).2, k _]⟩
  | mul _ _ a b => obtain ⟨x, e, a⟩ := a; obtain ⟨y, f, b⟩ := b; exact ⟨x * y, by simp [e, f], fun z z' k => by simpa using a _ _ (b z z' k)⟩
  | add _ _ a b => obtain ⟨x, e, a⟩ := a; obtain ⟨y, f, b⟩ := b; exact ⟨x + y, by simp [e, f], fun z z' k T => by simp [a z z' k T, b z z' k T]⟩
end

variable {K : Type} [Field K] {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {τ : 𝔣.Tower 𝔫} {ρ : OO 𝔣.Λ →+* B} {Z : Set (𝔣.Ops 𝔫)} {J 𝔮 : Ideal (𝕋 (OO W) D.K n)}

theorem mult : Mult (𝔣.cxR τ ρ) := fun i z => by simp only [homologyMap_op_eq_rep, rep_mul, rep_one, implies_true, and_self]

theorem of_has {g : _ →+* B} {val} (h : 𝔣.Has τ g val) : ∃ (x : _) (l : _ →ₗ[B] B), ∀ T, l (hm (Sh.top (n + 1) 𝔫.K) ((𝔣.cxR τ (g.comp 𝔣.ι)).op T) x) = val T := by
  obtain ⟨-, c, e⟩ := has_iff.1 h
  obtain ⟨x, l, -, k, -⟩ := of_vec c
  exact ⟨x, l, fun T => (k _).trans (e T)⟩

variable (Z J) in
structure Val (g : 𝕋 (OO W) D.K n →+* B) (θ : 𝔣.Ops 𝔫 → B) : Prop where
  th : 𝔣.HasTheta Z J
  le : J ≤ RingHom.ker g
  has : 𝔣.Has (𝔣.ord 𝔫) g θ
  val : ∀ T ∈ 𝔣.polys Z, 𝔣.ThVal J g T (θ T)

namespace Val
variable {g : 𝕋 (OO W) D.K n →+* K} {θ : 𝔣.Ops 𝔫 → K} (h : Val Z J g θ)
include h
theorem one : θ 1 = 1 := (h.val 1 (Subring.one_mem _)).unique h.le h.th.one
theorem mul (T) (a : T ∈ 𝔣.polys Z) (U) (b : U ∈ 𝔣.polys Z) : θ (T * U) = θ T * θ U := (h.val _ (Subring.mul_mem _ a b)).unique h.le (h.th.mul a b (h.val _ a) (h.val _ b))
theorem hecke (v : TamePrime D.K) (m : v.1 ∉ S.primes) (i) : θ (𝔫.hecke _ S _ v.1 i) = g ((uT _ _ n).rev v i) :=
  (h.val _ (Subring.subset_closure (.inr (.inl ⟨_, _, rfl⟩)))).unique h.le (h.th.hecke m i)

theorem poly [Algebra B K] {G : Type*} (a : G → _) (t) (hZ : ∀ T ∈ Z, Poly a t ((𝔣.cxR τ ρ).op T) (θ T))
    (hv : ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i : Fin (n + 1), Poly a t ((𝔣.cxR τ ρ).op (𝔫.hecke _ S _ v.1 (i + 1))) (g ((uT _ _ n).rev v (i + 1)))) (T) (m : T ∈ 𝔣.monos Z) :
    Poly a t ((𝔣.cxR τ ρ).op T) (θ T) := by
  obtain ⟨x, l, k⟩ := of_has h.has
  have one : Poly a t ((𝔣.cxR τ ρ).op 1) (θ 1) := ⟨1, fun j => by rw [homologyMap_op_eq_rep, RingHom.map_one, map_one], by rw [h.one, map_one]⟩
  have zero : Poly a t ((𝔣.cxR τ ρ).op 0) (θ 0) := ⟨0, fun j => by rw [homologyMap_op_eq_rep, RingHom.map_zero, map_zero], by rw [← k, homologyMap_op_eq_rep, RingHom.map_zero, map_zero]; exact l.map_zero.symm⟩
  have cg {T U : 𝔣.Ops 𝔫} (e : ∀ᶠ i in Pat.StageUltrafilter₃, T i = U i) (P : Poly a t ((𝔣.cxR τ ρ).op U) (θ U)) : Poly a t ((𝔣.cxR τ ρ).op T) (θ T) := by rwa [← k, op_congr e, op_congr e, k]
  induction m using Submonoid.closure_induction with
  | one => exact one
  | mul T U mT mU a b =>
    obtain ⟨x, a, a'⟩ := a; obtain ⟨y, b, b'⟩ := b
    exact ⟨x * y, fun j => by rw [map_mul, a, b]; simp only [homologyMap_op_eq_rep, RingHom.map_mul], by rw [map_mul, a', b', h.mul _ (Frame.monos_le mT) _ (Frame.monos_le mU)]⟩
  | mem T m =>
    obtain m | ⟨v, i, rfl⟩ := m; exact hZ T m
    by_cases m : v ∈ S.primes; exact cg ((ae_snd (𝔫.mem_lev S v)).mono fun _ k => if_pos (k.2 m)) zero
    by_cases o : i = 0 ∨ n + 1 < i; exact cg (hecke_ae m o) (by split_ifs; exacts [one, zero])
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (o ∘ .inl)
    have nw : ¬ Wild v := fun w => m (S.mem_primes.2 (S.isLevel.2 w))
    rw [h.hecke ⟨v, nw⟩ m]; exact hv ⟨v, nw⟩ m ⟨i, by omega⟩

theorem lower {𝔣' : Frame W n T} {Z' : Set (𝔣'.Ops 𝔫)} {J' θ' e} (V' : Val Z' J' g θ') (on_ : 𝔣.CutsOutRankOneEigenmodule (𝔣.ord 𝔫) g e θ) (supp : ∀ T ∈ e.support, T ∈ 𝔣.polys Z)
    {L κ : Type*} (X : L → 𝔣.Ops 𝔫) (X' : L → 𝔣'.Ops 𝔫) (mem : ∀ l, X' l ∈ 𝔣'.polys Z')
    (old : ∀ v ∉ T.primes, ∀ i, ∃ l, X l = 𝔫.hecke _ S _ v i ∧ X' l = 𝔫.hecke _ T _ v i) (u : κ → TamePrime D.K) (s : κ → ℕ)
    (new : ∀ v : TamePrime D.K, v.1 ∉ S.primes → v.1 ∈ T.primes → ∀ i : Fin (n + 1), ∃ k, u k = v ∧ s k = i + 1) {a}
    (C : Cones (Set.range .inr) a (hi κ (𝔣'.cxR (𝔣'.ord 𝔫) (g.comp 𝔣'.ι)) X'))
    (ha : a = lo (𝔣.cxR (𝔣.ord 𝔫) (g.comp 𝔣.ι)) X (fun k => 𝔫.hecke _ S _ (u k).1 (s k)) s fun k => g ((uT _ _ n).rev (u k) (s k))) (z : Z = ∅) :
    ∃ (x : _) (l : _ →ₗ[K] K), (∀ T, l (hm (Sh.top (n + 1) 𝔫.K) ((𝔣.cxR (𝔣.ord 𝔫) (g.comp 𝔣.ι)).op T) x) = θ T) ∧
      ∀ y, l (ev a _ y x) = FreeAlgebra.lift K (Sum.elim (fun l => θ' (X' l)) 0) y := by
  obtain ⟨-, c, pr, hv⟩ := on_iff.1 on_
  obtain ⟨x, l, one, k, P⟩ := of_vec c
  simp only [← k] at hv
  replace P := P _ pr
  obtain ⟨x', l', hv'⟩ := of_has V'.has
  have po := h.poly a (Sum.elim (fun l => θ' (X' l)) 0) (fun _ m => (z.le m).elim) fun v m i => by
    subst ha
    by_cases o : v.1 ∈ T.primes
    · obtain ⟨k, rfl, e⟩ := new v m o i; rw [← e]; exact Poly.new _ k
    · obtain ⟨l, e, e'⟩ := old v o (i + 1); rw [← V'.hecke v o, ← e, ← e']; exact Poly.old _ l
  obtain ⟨y, ey, vy⟩ := Poly.act (θ := θ) (e := e) (a := a) (t := Sum.elim (fun l => θ' (X' l)) 0) fun T m => by
    obtain ⟨z, s, k⟩ := h.th.expand (supp T m)
    rw [← (k K).1, (h.val T (supp T m)).unique h.le ((k K).2 g θ fun T m => h.val T (Frame.monos_le m))]
    exact Poly.act fun T m => po T (s T (Finsupp.support_mapRange m))
  refine ⟨x, l, hv, C.value _ x' l' (hi_val mult _ mem V'.one V'.mul x' l' hv') one (vy.trans ?_) (ey _ ▸ P.1) fun j l => (ey j).trans (P.2 j l)⟩
  have := sum_val l x e
  simpa only [P.1, one, one_smul, hv] using this.symm
end Val

variable [IsLocalRing B] {g : 𝕋 (OO W) D.K n →+* B} {P : Prop}

variable (τ Z J g P) in
def Univ : Prop := ∃ e : 𝔣.Ops 𝔫 →₀ B, (∀ T ∈ e.support, T ∈ 𝔣.monos Z) ∧
  (∀ θ : _ → ResidueField B, (∀ T ∈ 𝔣.polys Z, 𝔣.ThVal J ((residue B).comp g) T (θ T)) → ∑ T ∈ e.support, e T • θ T ≠ 0) ∧
  letI X := 𝔣.cxR τ (g.comp 𝔣.ι); letI j : ℤ := Sh.top (n + 1) 𝔫.K
  (∀ z, hm (j + 1) (X.act e) z = 0) ∧ ∀ x (l : _ →ₗ[B] B), IsUnit (l (hm j (X.act e) x)) →
    (∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, l (hm j (X.act e) (hm j (X.op (𝔫.hecke _ S _ v.1 i)) x)) = g ((uT _ _ n).rev v i) * l (hm j (X.act e) x)) → P

theorem Univ.of_has (U : Univ τ Z J g P) {val} (h : 𝔣.Has τ g val) (th : ∀ T ∈ 𝔣.polys Z, 𝔣.ThVal J ((residue B).comp g) T (residue B (val T))) : P := by
  obtain ⟨e, -, ne, -, U⟩ := U
  obtain ⟨x, l, k⟩ := PurityFamilies.of_has h
  refine U x l ((residue_ne_zero_iff_isUnit _).1 ?_) fun v m i => ?_
  · simp only [sum_val, k, map_sum (residue B)]; exact ne _ th
  · simp only [sum_val, (mult _ _).2, k, (h.1 v m i _).1, Finset.mul_sum, mul_smul_comm]

theorem hecke_val {g : _ →+* R} {val} (h : 𝔣.Has τ g val) (v : TamePrime D.K) (m : v.1 ∉ S.primes) (i) : val (𝔫.hecke _ S _ v.1 i) = g ((uT _ _ n).rev v i) := by
  obtain ⟨-, c, e⟩ := has_iff.1 h
  obtain ⟨x, l, one, k, -⟩ := of_vec c
  have := (h.1 v m i 1).1
  rwa [one_mul, ← e 1, ← k, homologyMap_op_eq_rep, rep_one, one, mul_one] at this

theorem Univ.of_lower [IsNoetherianRing B] {𝔣' : Frame W n T} {τ' : 𝔣'.Tower 𝔫} {Z' J' θ} (U : Univ τ' Z' J' g P) (V' : Val Z' J' ((residue B).comp g) θ) (le : S.primes ⊆ T.primes)
    (un : IsUnit (p : B)) (fin : ∃ c, 𝔫.IsFin 𝔣.y.st (p ^ c) τ) {e val e₀} (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) (on_ : 𝔣.CutsOutRankOneEigenmodule τ g e val) (supp : ∀ T ∈ e.support, T ∈ 𝔣.monos Z)
    (V : Val ∅ J ((residue B).comp g) (residue B ∘ val)) (on₀ : 𝔣.CutsOutRankOneEigenmodule (𝔣.ord 𝔫) ((residue B).comp g) e₀ (residue B ∘ val)) (supp₀ : ∀ T ∈ e₀.support, T ∈ 𝔣.polys ∅)
    {L κ : Type*} (X : L → 𝔣.Ops 𝔫) (X' : L → 𝔣'.Ops 𝔫) (mem : ∀ l, X' l ∈ 𝔣'.polys Z') (all : Z' ⊆ Set.range X')
    (old : ∀ v ∉ T.primes, ∀ i, ∃ l, X l = 𝔫.hecke _ S _ v i ∧ X' l = 𝔫.hecke _ T _ v i) (u : κ → TamePrime D.K) (s : κ → ℕ) (off : ∀ k, (u k).1 ∉ S.primes)
    (new : ∀ v : TamePrime D.K, v.1 ∉ S.primes → v.1 ∈ T.primes → ∀ i : Fin (n + 1), ∃ k, u k = v ∧ s k = i + 1)
    (C : Cones (Set.range .inr) (lo (𝔣.cxR τ (g.comp 𝔣.ι)) X (fun k => 𝔫.hecke _ S _ (u k).1 (s k)) s fun k => g ((uT _ _ n).rev (u k) (s k))) (hi κ (𝔣'.cxR τ' (g.comp 𝔣'.ι)) X'))
    (C₀ : letI g := (residue B).comp g; Cones (Set.range .inr) (lo (𝔣.cxR (𝔣.ord 𝔫) (g.comp 𝔣.ι)) X (fun k => 𝔫.hecke _ S _ (u k).1 (s k)) s fun k => g ((uT _ _ n).rev (u k) (s k)))
      (hi κ (𝔣'.cxR (𝔣'.ord 𝔫) (g.comp 𝔣'.ι)) X')) : P := by
  obtain ⟨E, sE, ne, up, U⟩ := U
  obtain ⟨x, l, -, hv, ex, el⟩ := exists_eigen hZ (fun T m => Frame.monos_le (supp T m)) (on_iff.1 on_).2
  obtain ⟨x₀, l₀, hv₀, value⟩ := V.lower V' on₀ supp₀ X X' mem old u s new C₀ rfl rfl
  have po := V'.poly (hi κ (𝔣'.cxR τ' (g.comp 𝔣'.ι)) X') (Sum.elim (fun l => θ (X' l)) 0) (fun T m => by obtain ⟨l, rfl⟩ := all m; exact Poly.hi _ l)
    fun v m i => by obtain ⟨l, -, e⟩ := old v m (i + 1); rw [← V'.hecke v m, ← e]; exact Poly.hi _ l
  obtain ⟨x', l', a, b⟩ := C.lower (noeth_perf un (perf V.th.deep fin.choose_spec _)) (Poly.act fun T m => po T (sE T m)) (ne θ V'.val) up x l
    (fun k z => by rw [homologyMap_op_eq_rep, el, hecke_val on_.has _ (off k)]) (lo_val mult mult x x₀ l l₀ (fun T => by rw [hv₀, homologyMap_op_eq_rep, hv]; rfl) value)
  refine U x' l' a fun v m i => ?_
  obtain ⟨l, e, e'⟩ := old v m i
  have := b l _ (by rw [e, homologyMap_op_eq_rep, ex])
  rw [hi, Sum.elim_inl, e'] at this
  rw [this, LinearMap.map_smul, l'.map_smul, hecke_val on_.has v fun k => m (le k), smul_eq_mul]

end ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
