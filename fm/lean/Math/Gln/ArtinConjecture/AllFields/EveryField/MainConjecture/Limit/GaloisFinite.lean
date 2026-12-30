import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.GroupDeterminant
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.MC.DeterminantLimit.GaloisLimit
open ArtinSoluble Function
variable {p n : ℕ} [Fact p.Prime] {K : LimitField p} {S Z : Set (Place p)} {N Q M Λ A ι κ σ I X : Type} [Monoid N] [Group Q] [AddCommGroup M]

def Tor (n : ℕ) : Type := Multiplicative (nsmulAddMonoidHom (α := AddCircle (1 : ℚ)) n).ker
instance : CommGroup (Tor n) := inferInstanceAs (CommGroup (Multiplicative _))
instance : TopologicalSpace (Tor n) := ⊥
instance : DiscreteTopology (Tor n) := ⟨rfl⟩
instance [NeZero n] : Finite (Tor n) := (AddCircle.finite_torsion (1 : ℚ) (NeZero.pos n)).to_subtype
theorem Tor.pow (x : Tor n) : x ^ n = 1 := Subtype.ext x.2

theorem Tor.sep (h : ∀ x : M, n • x = 0) {x : M} (k : ∀ χ : M → Tor n, χ 0 = 1 → (∀ a b, χ (a + b) = χ a * χ b) → χ x = 1) : x = 0 :=
  CharacterModule.eq_zero_of_character_apply fun c => congrArg Subtype.val <|
    k (fun a => ⟨c a, show n • c a = 0 by rw [← map_nsmul, h, map_zero]⟩) (Subtype.ext (map_zero c)) fun a b => Subtype.ext (map_add c a b)

variable (S) in
def Nice (r : K.toSubgroup → N) : Prop := IsLocallyConstant r ∧ ∀ g ∈ inertiaOff K.toSubgroup S, r g = 1

variable (S) in
def Test (r : K.toSubgroup →* N) (c : K.toSubgroup → Tor n) : Prop := Nice S c ∧ ∀ a b, r a = 1 → c (a * b) = c a * c b

structure Univ (S : Set (Place p)) (n : ℕ) (r : K.toSubgroup →* N) (q : K.toSubgroup →* Q) (ψ : Q → N) : Prop where
  nice : Nice S q
  surj : Surjective q
  rep : ∀ g, r g = ψ (q g)
  ker : ∀ g, q g = 1 → ∀ c : K.toSubgroup → Tor n, Test S r c → c g = 1

variable [CommRing Λ] [CommRing A] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def fam (ψ : Q → Matrix ι ι A) (D : σ → Q → Prop) (o : σ) : Families A A (σ × Q) ι := fun M _ i _ _ =>
  letI := i
  { carrier := {x | (∀ i a b, x (i, a * b) = x (o, a) + matVecLin M (ψ a) (x (i, b))) ∧ ∀ i d, D i d → x (i, d) = x (i, 1)}
    zero_mem' := by simp only [Set.mem_setOf, Pi.zero_apply, map_zero]; simp
    add_mem' := fun a b => ⟨fun _ _ _ => by simp only [Pi.add_apply, a.1, b.1, map_add]; abel, fun i d h => congrArg₂ (· + ·) (a.2 i d h) (b.2 i d h)⟩
    smul_mem' := fun t _ a => ⟨fun _ _ _ => by simp only [Pi.smul_apply, a.1, map_smul, smul_add], fun i d h => congrArg (t • ·) (a.2 i d h)⟩ }

def IsDet [Algebra Λ A] (F : Families Λ A I ι) (e : X → κ → I × ι) (Δ : X → A) : Prop :=
  ∃ (n : ℕ) (D : Matrix (Fin n) (Fin n ⊕ κ) A) (u : _), Presents F D u ∧ ∀ g, Δ g = (D.fromRows (.of fun i => u (e g i).1 (e g i).2)).det

theorem IsDet.factor [Algebra Λ A] {F : Families Λ A I ι} {e e' : X → κ → I × ι} {Δ Δ'} (h : IsDet F e Δ) (h' : IsDet F e' Δ') :
    ∃ r, ∀ g g', e' g' = e g → Δ' g' = r * Δ g := by
  obtain ⟨n, D, u, P, h⟩ := h
  obtain ⟨n', D', u', P', h'⟩ := h'
  obtain ⟨y, hy, k : (fun t => mvec (u' t) y) = fun t => mvec (u t) (RowCoker.gen D)⟩ := (P' _).surjOn ((P _).mapsTo (RowCoker.rel D))
  obtain ⟨r, hr⟩ := DetForm.exists_factor_of_span D D' y hy (top_unique (P.span_univ.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨t, i, rfl⟩
    rw [← RowCoker.matVec_gen, ← congrFun k t]
    exact (Submodule.mem_span_range_iff_exists_fun A).2 ⟨_, rfl⟩))))
  exact ⟨r, fun g g' x => by rw [h, h', x]; exact hr _ _ (funext fun i => (congrFun₂ k (e g i).1 (e g i).2).symm)⟩

variable {q : K.toSubgroup →* Q} {ψ : Q → Matrix ι ι A} {v : σ → Place p} {D : σ → Q → Prop} (hZ : IsStable K Z) (ch : (n : A) = 0)

section
variable [Algebra Λ A] [Module A M] [Module Λ M] [IsScalarTower Λ A M] {r : MatRep K.toSubgroup ι A} (U : Univ S n r q ψ)
  {k : ℕ} (nil : ∀ a ∈ Ring.jacobson Λ ^ k, algebraMap Λ A a = 0) {b : Place p × Place p → ι → M} {z w : Place p}
include hZ

theorem sym_smul (h : IsSymbol Λ (r.tensor M) (inertiaOff _ S) Z b) (hz : z ∈ Z) (hw : w ∈ Z) (g : K.toSubgroup) :
    b (z, g • w) = b (z, g • z) + r.tensor M g (b (z, w)) := by
  rw [← h.equiv, h.add z hz (g • z) (hZ g g.2 z hz) (g • w) (hZ g g.2 w hw)]

include ch U nil
theorem sym_congr (h : IsSymbol Λ (r.tensor M) (inertiaOff _ S) Z b) (hz : z ∈ Z) (hw : w ∈ Z) {g x} (e : q g = q x) : b (z, g • w) = b (z, x • w) := by
  obtain ⟨g, rfl⟩ := mul_right_surjective x g
  replace e : q g = 1 := by simpa using e
  have add (g x : K.toSubgroup) {w} (hw : w ∈ Z) (e : r g = 1) : b (z, (g * x) • w) = b (z, g • z) + b (z, x • w) := by
    rw [mul_smul, sym_smul hZ h hz (w := x • w) (hZ x x.2 w hw), MatRep.tensor_apply, e, matVec_one]
  rw [add g x hw (by rw [U.rep, e, ← q.map_one, ← U.rep, map_one]), add_eq_right]
  refine Tor.sep (n := n) (fun _ => by rw [← Nat.cast_smul_eq_nsmul A, ch, zero_smul]) fun χ zero mul =>
    U.ker g e (fun g => χ (b (z, g • z))) ⟨⟨?_, fun g m => (congrArg χ (h.unr z hz g m)).trans zero⟩, fun a c e => (congrArg χ (add a c hz e)).trans (mul ..)⟩
  exact ((h.cont z hz).isLocallyConstant (n := k) fun a m _ => by rw [← algebraMap_smul A, nil a m, zero_smul]).comp χ

theorem bijOn (R : IsReps K Z v) (hD : ∀ i a, D i a ↔ ∃ g : K.toSubgroup, g.1 ∈ (v i).D ∧ q g = a) (o) {s : Q → K.toSubgroup} (hs : ∀ a, q (s a) = a) :
    Set.BijOn (fun (b : Place p × Place p → ι → M) (t : σ × Q) => b (v o, s t.2 • v t.1)) (r.H1 Λ S Z M) (fam ψ D o M) := by
  have key {b} (h : b ∈ r.H1 Λ S Z M) (g i) : b (v o, s (q g) • v i) = b (v o, g • v i) := sym_congr hZ ch U nil h (R.mem o) (R.mem i) (hs _)
  have mem (g : K.toSubgroup) (z) : g • z ∈ Z ↔ z ∈ Z := ⟨fun h => inv_smul_smul g z ▸ hZ _ g⁻¹.2 _ h, hZ g g.2 z⟩
  have surj {z} (h : z ∈ Z) : ∃ i, ∃ g : K.toSubgroup, g • v i = z := (R.surj z h).imp fun _ ⟨g, m, e⟩ => ⟨⟨g, m⟩, e⟩
  refine ⟨fun b h => ⟨fun i => U.surj.forall₂.2 fun g x => ?_, fun i d m => ?_⟩, fun b h b' h' e => funext fun (z, w) => ?_, fun x ⟨mul, stab⟩ => ?_⟩
  · simp only [← map_mul, key h, ← U.rep, mul_smul]; exact sym_smul hZ h (R.mem o) ((mem ..).2 (R.mem i)) g
  · obtain ⟨g, e, rfl⟩ := (hD i d).1 m
    simp only [← q.map_one, key h, one_smul]; exact congrArg (fun w => b (_, w)) (Place.mem_D.1 e)
  · have {z} (m : z ∈ Z) : b (v o, z) = b' (v o, z) := by
      obtain ⟨i, g, rfl⟩ := surj m; rw [← key h, ← key h']; exact congrFun e (i, q g)
    by_cases m : z ∈ Z ∧ w ∈ Z
    · rw [eq_sub_of_add_eq' (h.add _ (R.mem o) z m.1 w m.2), eq_sub_of_add_eq' (h'.add _ (R.mem o) z m.1 w m.2), this m.1, this m.2]
    · rw [h.zero z w m, h'.zero z w m]
  obtain ⟨φ, hφ⟩ := (factorsThrough_iff (f := fun t : σ × K.toSubgroup => t.2 • v t.1) fun t => x (t.1, q t.2)).1 fun (i, g) (j, a) e => by
    obtain ⟨g, rfl⟩ := mul_left_surjective a g
    replace e : g • v i = v j := by simpa [mul_smul] using e
    obtain rfl := R.inj i j g g.2 e
    dsimp only
    rw [map_mul, mul, stab i (q g) ((hD ..).2 ⟨g, Place.mem_D.2 e, rfl⟩), ← mul, mul_one]
  replace hφ (g : K.toSubgroup) (i) : φ (g • v i) = x (i, q g) := (congrFun hφ (i, g)).symm
  have act (g : K.toSubgroup) {z} (m : z ∈ Z) : φ (g • z) = x (o, q g) + r.tensor M g (φ z) := by
    obtain ⟨i, a, rfl⟩ := surj m; rw [smul_smul, hφ, hφ, map_mul, mul, ← U.rep]; rfl
  classical
  refine ⟨fun t => if t.1 ∈ Z ∧ t.2 ∈ Z then φ t.2 - φ t.1 else 0,
    ⟨fun _ _ h => if_neg h, by simp +contextual, fun g z w => ?_, fun z m g h => ?_, fun z m => .of_isLocallyConstant ?_⟩, funext fun t => ?_⟩
  · simp only [mem]; split_ifs with m
    exacts [by rw [act g m.1, act g m.2, map_sub, add_sub_add_left_eq_sub], (map_zero _).symm]
  · obtain ⟨i, a, rfl⟩ := surj m; simp [smul_smul, hφ, U.nice.2 g h]
  · obtain ⟨i, a, rfl⟩ := surj m
    simp only [mem, R.mem, and_self, if_true, smul_smul, hφ, map_mul]; exact U.nice.1.comp fun c => x (i, c * q a) - x (i, q a)
  have : x (o, 1) = 0 := by simpa using act 1 (R.mem o)
  have : φ (v o) = 0 := by simpa [this] using hφ 1 o
  simp [mem, R.mem, hφ, hs, this]
end

include hZ ch in
theorem IsDet.finite {ρ : MatRep K.toSubgroup ι Λ} (φ : Λ →+* A) (U : Univ S n (ρ.map φ) q ψ) (nil : ∃ k : ℕ, ∀ a ∈ Ring.jacobson Λ ^ k, φ a = 0)
    (R : IsReps K Z v) (hD : ∀ i a, D i a ↔ ∃ g : K.toSubgroup, g.1 ∈ (v i).D ∧ q g = a) {o} {Δ : (κ → K.toSubgroup × ι) → Λ}
    (h : IsDet (ρ.H1 Λ S Z) (fun g i => ((v o, (g i).1 • v o), (g i).2)) Δ) : IsDet (fam ψ D o) (fun g i => ((o, q (g i).1), (g i).2)) (φ ∘ Δ) := by
  obtain ⟨m, B, u, P, e⟩ := h
  obtain ⟨k, nil⟩ := nil
  choose s hs using U.surj
  algebraize [φ]
  replace P := P.base_symbol A
  have key (M : Type) [AddCommGroup M] [Module A M] : Set.BijOn (fun (x : _ → M) (t : σ × Q) => mvec ((u (v o, s t.2 • v t.1)).map φ) x)
      {x | mvec (B.map φ) x = 0} (fam ψ D o M) ∧ ∀ x : _ → M, mvec (B.map φ) x = 0 → ∀ g : K.toSubgroup,
      mvec ((u (v o, g • v o)).map φ) x = mvec ((u (v o, s (q g) • v o)).map φ) x := by
    let _ : Module Λ M := .compHom M φ
    have : IsScalarTower Λ A M := .of_algebraMap_smul fun _ _ => rfl
    exact ⟨(bijOn (Λ := Λ) hZ ch U nil R hD o hs).comp (P M), fun x h g => sym_congr (Λ := Λ) hZ ch U nil ((P M).mapsTo h) (R.mem o) (R.mem o) (hs _).symm⟩
  refine ⟨m, B.map φ, fun t => (u (v o, s t.2 • v t.1)).map φ, fun M a b _ _ => (@key M a b).1, fun g => ?_⟩
  rw [comp_apply, e, φ.map_det, RingHom.mapMatrix_apply, Matrix.fromRows_map]
  exact C.Gal.ArtinFormalism.det_congr fun M _ _ x h i => congrFun ((key M).2 x h (g i).1) (g i).2

end ArtinAllFields.EF.MC.DeterminantLimit.GaloisLimit
