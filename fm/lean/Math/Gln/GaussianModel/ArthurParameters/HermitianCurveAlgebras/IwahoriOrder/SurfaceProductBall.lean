import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.IwahoriOrder.ModuleSystemNetwork
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.IwahoriOrder.BundleLift
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.IwahoriOrder.NetProduct
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.IwahoriOrder.Defs
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Segre.Cohomology

namespace ArthurParameters.Spectator

open RamanujanBound Variety Function Module _root_.ArthurParameters.Spectator.Order
open scoped TensorProduct

noncomputable section

variable {k O O' G ι : Type} [Field k] [CommRing O] [Algebra k O] [CommRing O'] [Algebra k O'] {q c n : ℕ} {F : Filt k O} {w a : O}

variable (k q) in
def Herm.filt : Filt k (Herm k q) := ⟨fun j : ℕ => Herm.F k q j, fun _ => Herm.one_mem (by omega),
  fun {i j _ _} a b => by rw [Nat.cast_add]; exact SetLike.mul_mem_graded (A := Herm.F k q) a b⟩

theorem Filt.int_tensor (F : Filt k O) : (F.tensor (Herm.filt k q)).int = segre q F.int := funext fun j => by cases j; exacts [rfl, (segre_neg (by omega)).symm]

theorem Filt.coord_mem (hw : w ∈ F 1) (ha : a ∈ F 1) (i) : segreCoord k q w a i ∈ F.tensor (Herm.filt k q) 1 := segreCoord_mem (F := F.int) (F.one 1) hw ha i

def Filt.segreRees (hw : w ∈ F 1) (ha : a ∈ F 1) : Rees ((F.tensor (Herm.filt k q)).toFAlg (coord_mem hw ha)).alg (segre q F.int) (segreCoord k q w a) :=
  let R := (F.tensor (Herm.filt k q)).rees (coord_mem hw ha); ⟨R.hom, fun j => congrFun (F.int_tensor (q := q)) j ▸ R.bijOn j, R.hom_coord⟩

theorem extend_coord (f : O →ₐ[k] O') : extend _ f ∘ segreCoord k q w a = segreCoord k q (f w) (f a) := by ext i; fin_cases i <;> simp [segreCoord]

variable [NeZero q]

instance (j) : Module.Finite k (Herm.filt k q j) := .of_fg (Herm.fg j)

theorem Filt.Reg.segre (h : F.Reg ![1, w, a] q) (hw : w ∈ F 1) (ha : a ∈ F 1) : (F.tensor (Herm.filt k q)).Reg (segreCoord k q w a) q :=
  have m : ∀ i, ![1, w, a] i ∈ F 1 := by simp [Fin.forall_fin_succ, F.one, *]
  ⟨_, (toFAlg _ (coord_mem hw ha)).isRees, fun _ l => (segreRees hw ha).good_segre (F.rees m) l (Order.Reg.good h (F.toFAlg m).isRees l)⟩

namespace Divisor

variable {S N C : Type} [CommRing S] [Algebra k S] [CommRing N] [Algebra k N] [CommRing C] [Algebra k C] (X : Divisor k S N C) (hq : 3 ≤ q)

include hq in
theorem reg (f : S →ₐ[k] O) (m : ∀ x ∈ X.FS 1, f x ∈ F 1) (i) (h : Steady F (![1, f X.w, f X.a] i) 3) :
    (F.tensor (Herm.filt k q)).Reg (extend _ f ∘ segreCoord k q X.w X.a) q := by
  rw [extend_coord]
  exact (h.reg (by simp [Fin.forall_fin_succ, F.one, m _ X.w_mem, m _ X.a_mem]) rfl hq).segre (m _ X.w_mem) (m _ X.a_mem)

theorem finite_N (j) : Module.Finite k (X.FN j) :=
  ((Dim.map ⟨X.finite (j + 3), le_rfl⟩ X.π.toLinearMap).of_le fun _ h => X.surj _ (by omega) (X.FN.mono h (by omega))).1

def setup : Setup k 5 q where
  S := .of k (S ⊗[k] Herm k q)
  N := .of k (N ⊗[k] Herm k q)
  C := .of k (C ⊗[k] Herm k q)
  FS := X.FS.tensor (Herm.filt k q)
  FN := X.FN.tensor (Herm.filt k q)
  FC := X.FC.tensor (Herm.filt k q)
  π := extend _ X.π
  φ := extend _ X.φ
  t := segreCoord k q X.w X.a
  t' := segreCoord k q X.w' 0
  mem := Filt.coord_mem X.w_mem X.a_mem
  mem' := Filt.coord_mem X.w'_mem (zero_mem _)
  zero := rfl
  φ_t := congrFun (show extend _ X.φ ∘ segreCoord k q X.w' 0 = extend _ X.π ∘ segreCoord k q X.w X.a by
    rw [extend_coord, extend_coord, X.φ_w, map_zero, (X.ker _).2 dvd_rfl])
  π_mem j _ := Filt.extend_mem (X.π_mem j)
  φ_mem j _ := Filt.extend_mem (X.φ_mem j)
  surj j l := (Filt.tensor_mono (X.surj j (hq.trans l))).trans congr($(Filt.map_tensor (F := X.FS) (H := Herm.filt k q) X.π) j).ge
  finite j := (Dim.tensor ⟨X.finite j, le_rfl⟩).1
  reg := by
    have m : ∀ i, ![1, X.w, X.a] i ∈ X.FS 1 := by simp [Fin.forall_fin_succ, X.FS.one, X.w_mem, X.a_mem]
    exact (Filt.Reg.of_quot (Steady.reg (t := X.π ∘ ![1, X.w, X.a]) (i := 1) X.steady (fun i => X.π_mem _ _ (m i)) (map_one X.π) hq) m 2 X.regular X.ker X.cancel
      X.π_mem fun j l => X.surj j (hq.trans l)).segre X.w_mem X.a_mem
  reg' := X.reg hq X.π (X.π_mem 1) 1 X.steady
  fg := by
    have w := X.π_mem _ _ X.w_mem
    have a := X.π_mem _ _ X.a_mem
    let R := ((X.FN.tensor (Herm.filt k q)).toFAlg (Filt.coord_mem w a)).isRees
    refine ⟨_, ⟨R.hom, R.bijOn, fun i m => (R.smul i m).trans congr($((extend_coord (q := q) (w := X.w) (a := X.a) X.π).symm) i * R.hom m)⟩,
      (Filt.segreRees w a).finite_segre (fun j => Module.Finite.iff_fg.1 (finite_int X.finite_N j)) (Filter.eventually_atTop.2 ⟨3, fun j l => ?_⟩)⟩
    lift j to ℕ using by omega
    exact X.steady.2 j (by omega)

variable (k q) in
abbrev HermJet (b : ℕ) : Type := Herm k q ⧸ Ideal.span {Herm.y k q ^ (b + 1)}

variable (k q) in
def size (b : ℕ) : ℕ := finrank k (Herm.filt k q b) ⊔ finrank k (HermJet k q b)

theorem nice {b s : ℕ} (h : HasNet X.FS X.π X.φ X.a G ι O (b + q) s) :
    ∃ Y : Net (X.setup hq).FS (X.setup hq).π (X.setup hq).φ G ι (O ⊗[k] HermJet k q (b + q)) (b + q), (X.setup hq).Nice Y (s * size k q (b + q)) := by
  obtain ⟨Y, U, E, T, fin, u, e, j⟩ := h
  have : Module.Finite k Y.J := have := j.1; .equiv Submodule.topEquiv
  have comp {A B C : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
      ⇑(extend (Herm k q) (g.comp f)) = extend _ g ∘ extend _ f := funext fun x => x.inductionOn (fun _ _ => rfl) (by simp +contextual)
  have inj : ∀ y ∈ Herm.filt k q (b + q), Ideal.Quotient.mkₐ k (.span {Herm.y k q ^ (b + q + 1)}) y = 0 → y = 0 := fun y m z =>
    Herm.eq_zero_of_dvd (j := (b + q : ℕ)) (n := b + q + 1) m (by omega) ((Ideal.Quotient.eq_zero_iff_dvd ..).1 z)
  have U' (g) := X.reg hq (Y.res g) (fun _ => Y.res_mem g) 2 (U g)
  have E' (i g) := X.reg hq ((Y.β i).comp (Y.res g)) (fun _ h => (Y.edge_mem i (Y.res_mem g h)).2) 2 (E i g)
  have T' (g) := X.reg hq (F := Y.FU.map Y.cut) (Y.cut.comp (Y.res g)) (fun _ h => ⟨_, Y.res_mem g h, rfl⟩) 2 (T g)
  simp only [comp, ← Filt.map_tensor] at E' T'
  have u' : Dim (Y.FU.tensor (Herm.filt k q) (b + q)) (s * size k q (b + q)) := u.tensor.mono (Nat.mul_le_mul_left _ le_sup_left)
  have e' : Dim (Y.FE.tensor (Herm.filt k q) (b + q)) (s * size k q (b + q)) := e.tensor.mono (Nat.mul_le_mul_left _ le_sup_left)
  have j' : Dim (⊤ : Submodule k (Y.J ⊗[k] HermJet k q (b + q))) (s * size k q (b + q)) := Dim.of_finite.mono <| by
    rw [finrank_tensorProduct, size]
    exact Nat.mul_le_mul ((finrank_top k Y.J).ge.trans j.2) le_sup_right
  have fin' (j) := And.intro (Dim.tensor (H := Herm.filt k q) ⟨(fin j).1, le_rfl⟩).1 (Dim.tensor (H := Herm.filt k q) ⟨(fin j).2, le_rfl⟩).1
  refine ⟨(Y.tensor (Herm.filt k q) _ inj :), ?_⟩
  constructor <;> dsimp only [Net.tensor, setup]
  · exact U'
  · exact E'
  · exact T'
  · exact fin'
  · exact u'
  · exact e'
  · exact j'

include hq in
theorem ball [Fintype ι] (A : ℕ → Type) [∀ b, CommRing (A b)] [∀ b, Algebra k (A b)] [∀ b, Module.Finite k (A b)] (s : ℕ → ℕ) (c : ℕ) :
    ∃ c' l m s', ∀ {S N C : Type} [CommRing S] [Algebra k S] [CommRing N] [Algebra k N] [CommRing C] [Algebra k C] (X : Divisor k S N C)
      (G : Type) [Fintype G] [Nonempty G] (Q n : ℕ), 0 < Q → (∀ b, HasNet X.FS X.π X.φ X.a G ι (A b) b (s b * Q)) →
      (∀ j, Fintype.card G * Q * j ≤ finrank k (X.FN (j + q))) → (∀ ℜ, Rees ℜ (segre q X.FC.int) (segreCoord k q X.w' 0) → Bounded ℜ c ∧ HasBall ℜ c n) →
      ∃ 𝔏 ℜ : (base k 5).Alg, Bounded 𝔏 c' ∧ Bounded ℜ c' ∧ Nonempty (Ball 𝔏 ℜ c' l m s' n) := by
  have le : q + c ≤ (5 + 2) * (q + c) := by omega
  refine ⟨(5 + 2) * (q + c), fun _ => Fintype.card (Option ι), fun b => finrank k (A (b + q) ⊗[k] HermJet k q (b + q)),
    fun b => (2 * Fintype.card (Option ι) * (s (b + q) * size k q (b + q)) : ℕ), fun X G _ _ Q n pos net large H => ?_⟩
  let S := X.setup hq
  obtain ⟨bounded, θ, round, dual⟩ := H S.curve.alg (Filt.segreRees X.w'_mem (zero_mem _))
  choose Y nice using fun b => X.nice hq (net (b + q))
  refine ⟨S.order.alg, S.curve.alg, S.bounded (by omega), ⟨bounded.1, fun j _ => bounded.2 j (by omega)⟩, ⟨S.corner.bisheaf, (Fintype.card G * Q : ℕ), by positivity,
    fun j => ?_, fun b => ((nice b).network (Fintype.equivFin _).symm (finBasis ..) (le_of_eq (by push_cast; field_simp))).some, θ,
    fun v l => (round v l).imp fun w h => ⟨⟨fun W m => by have := h.1.1 W m; omega, h.1.2.trans (Nat.cast_le.2 (by omega))⟩, h.2⟩, fun u l => ?_⟩⟩
  · rw [← Nat.cast_mul, Nat.cast_le, mul_assoc (2 * _)]
    exact (nice j).small.trans (le_trans (le_of_eq (by ring)) (Nat.le_mul_of_pos_left _ (by positivity)))
  obtain ⟨w, cheap, e⟩ := dual S.right.bisheaf (fun _ _ => rfl) (Fintype.card G * Q : ℕ) (by positivity) (.of_forall fun j => by
    rw [sq, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
    exact (Nat.mul_le_mul (large j) ((j.le_add_right q).trans (Herm.lt_finrank (k := k) (q := q) _).le)).trans
      ((S.right.quot.finrank_eq j).trans (Filt.finrank_tensor (F := X.FN) (H := Herm.filt k q) (j := j + q))).ge) u l
  obtain ⟨w', obj56, E⟩ := S.exists_lift_sum_finrank_sections_eq cheap
  refine ⟨w', obj56, fun i => ?_⟩
  filter_upwards [e i, Filter.eventually_ge_atTop 0] with j e l
  lift j to ℕ using l
  exact (E _ j).trans e

end Divisor

end

end ArthurParameters.Spectator
