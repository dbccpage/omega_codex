import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Surface.Curve

namespace ArthurParameters.Spectator.Surface

open PowerSeries Function Ideal.Quotient
open scoped Polynomial

noncomputable section

variable {k : Type} [Field k] {M D : ℕ}

abbrev Jet (R : Type) [CommRing R] (M : ℕ) : Type := R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ M}

def Jet.map {R R' : Type} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] (f : R⟦X⟧ →ₐ[k] R') (I : Ideal R') (h : f X ^ M ∈ I) : Jet R M →ₐ[k] R' ⧸ I :=
  Ideal.quotientMapₐ I f (by simpa)

theorem across_mem (c : k) : across c X ^ D ∈ box k M D := fun m _ => X_pow_dvd_iff.2 fun i l => by
  rw [← map_pow, coeff_across, coeff_X_pow]; simp [l.ne]

theorem toNode_mem : toNode X ^ M ∈ box k M D := fun m l => by simp [toNode, mapAlgHom_apply, coeff_X_pow, l.ne]

theorem dim_box (W : Submodule k (_ ⧸ box k M D)) : Dim W (M * D) := by
  refine ((Dim.of_coords (W := ⊤) (mkₐ k (box k M D)).toLinearMap (fun i : Fin M × Fin D => ⟨⟨fun f => coeff i.2 (coeff i.1 f), by simp⟩, by simp⟩) fun f _ h =>
    eq_zero_iff_mem.2 fun m a => X_pow_dvd_iff.2 fun i b => h (⟨m, a⟩, ⟨i, b⟩)).mono (by simp)).of_le fun x _ => ?_
  exact (mk_surjective x).imp fun _ e => ⟨trivial, e⟩

theorem dim_jet (K j M : ℕ) : Dim ((wt K j).map (mkₐ k (.span {(X : Ser k) ^ M})).toLinearMap) (M * (j + K * M + 1)) := by
  refine (Dim.of_coords _ (fun i : Fin M × Fin (j + K * M + 1) => ⟨⟨fun f : Ser k => (coeff i.1 f).coeff i.2, by simp⟩, by simp⟩) fun f w h =>
    (eq_zero_iff_dvd ..).2 (X_pow_dvd_iff.2 fun m a => Polynomial.ext fun i => ?_)).mono (by simp)
  obtain b | b := lt_or_ge i (j + K * M + 1)
  exacts [h (⟨m, a⟩, ⟨i, b⟩), w m i (by norm_cast; nlinarith)]

namespace Lines

variable (L : Lines k) (M)

def U : Type := Jet k[X] ((L.κ + 1) * M) × (L.Z → Jet k[X] M)

def E : Type := Jet k[X] M × (_ ⧸ box k M ((L.κ + 1) * M))

instance : CommRing (L.U M) := inferInstanceAs (CommRing (_ × _))
instance : Algebra k (L.U M) := inferInstanceAs (Algebra k (_ × _))
instance : CommRing (L.E M) := inferInstanceAs (CommRing (_ × _))
instance : Algebra k (L.E M) := inferInstanceAs (Algebra k (_ × _))

def toU : L.LineSeriesProduct →ₐ[k] L.U M := (mkₐ k _).prodMap ((mkₐ k _).compLeft _)

def lineFilt : Filt k (Jet k[X] M) := .map ⟨fun j => L.low j, fun _ => wt_mono one_wt (by positivity), fun a b => L.mul_low a b le_rfl⟩ (mkₐ k _)

def LocalPieceFiltration : Filt k (L.U M) := .prod (.map ⟨fun _ => wt 1 0, fun _ => one_wt, fun a b => mul_wt a b le_rfl⟩ (mkₐ k _)) ((L.lineFilt M).pi L.Z)

def LineProdTopFiltration : Filt k (L.E M) := (L.lineFilt M).prod ⟨fun _ => ⊤, fun _ => trivial, fun _ _ => trivial⟩

def line (z : L.Z) : L.U M →ₐ[k] Jet k[X] M := (Pi.evalAlgHom k (fun _ => Jet k[X] M) z).comp (AlgHom.snd k (Jet k[X] ((L.κ + 1) * M)) _)

def node (c : k) (Q : ℕ) : L.U M →ₐ[k] _ ⧸ box k Q ((L.κ + 1) * M) := (Jet.map (across c) _ (across_mem c)).comp (AlgHom.fst k _ (L.Z → Jet k[X] M))

def α (z : L.Z) : L.U M →ₐ[k] L.E M := (L.line M z).prod (L.node M z M)

def β (z : L.Z) (c : k) : L.U M →ₐ[k] L.E M :=
  ((AlgHom.id k (Jet k[X] M)).prod (Jet.map (R := k[X]) (M := M) toNode (box k M ((L.κ + 1) * M)) toNode_mem)).comp ((Jet.map (shift c) (.span {X ^ M}) (by simp)).comp (L.line M z))

variable {L M}

theorem toU_eq {x y : L.LineSeriesProduct} : L.toU M x = L.toU M y ↔ x - y ∈ L.null M :=
  Prod.ext_iff.trans (and_congr (Ideal.Quotient.eq.trans Ideal.mem_span_singleton)
    (funext_iff.trans (forall_congr' fun _ => Ideal.Quotient.eq.trans Ideal.mem_span_singleton)))

theorem α_eq_β {x y : L.LineSeriesProduct} {z c} : L.α M z (L.toU M x) = L.β M z c (L.toU M y) ↔
    X ^ M ∣ x.2 z - shift c (y.2 z) ∧ toNode (x.2 z) - across z.1 x.1 ∈ box k M ((L.κ + 1) * M) := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← Ideal.Quotient.eq]
  refine Prod.mk_inj.trans (and_congr_right (a := Ideal.Quotient.mk (.span {X ^ M}) (x.2 z) = Ideal.Quotient.mk _ (shift c (y.2 z))) fun e => ?_)
  have := congrArg (Jet.map toNode (box k M ((L.κ + 1) * M)) toNode_mem) e
  exact ⟨fun h => this.trans h.symm, fun h => h.symm.trans this⟩

theorem mem_localPieceFiltration {u : L.U M} {j} : u ∈ L.LocalPieceFiltration M j ↔ ∃ x ∈ L.light j, x.1 ∈ wt 1 0 ∧ L.toU M x = u := by
  refine ⟨fun ⟨⟨f, a, b⟩, h⟩ => ?_, fun ⟨x, a, b, e⟩ => e ▸ ⟨⟨_, b, rfl⟩, fun z _ => ⟨_, a z, rfl⟩⟩⟩
  choose g c d using fun z => h z trivial
  exact ⟨(f, g), c, a, Prod.ext b (funext d)⟩

theorem steady_line (z : L.Z) : Steady (L.lineFilt M) (mkₐ k _ (L.a.2 z)) 1 := by
  constructor <;> rintro j l _ ⟨f, hf, rfl⟩
  · rintro ⟨g, hg, e⟩
    have e : X ^ M ∣ g - L.a.2 z * f := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)
    refine ⟨PowerSeries.mk fun m => if m < M then coeff m f else 0, L.mem_low.2 fun m => ?_,
      Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (X_pow_dvd_iff.2 (by simp +contextual)))⟩
    rw [coeff_mk]
    split
    · exact natDegree_le (z := z) hf (sub_eq_zero.1 ((map_sub ..).symm.trans (X_pow_dvd_iff.1 e m ‹_›)) ▸ L.mem_low.1 hg m)
    · simp
  have n : z.1 ≠ 0 := ne_of_mem_of_not_mem z.2 L.zero
  have d : (.C z.1 * L.poly).natDegree = L.Λ.card := by rw [Polynomial.natDegree_C_mul n, L.natDegree]
  have N : 0 < L.Λ.card := L.natDegree ▸ Polynomial.le_natDegree_of_ne_zero (L.coeff_one ▸ one_ne_zero)
  have mul := a_mul z
  generalize Polynomial.C z.1 * L.poly = p at d mul
  have ne : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (d ▸ N)
  have hg : (PowerSeries.mk fun m => coeff m f / p) ∈ L.low j := L.mem_low.2 fun m => by
    rw [coeff_mk, Polynomial.div_def]
    refine (Polynomial.natDegree_C_mul_le ..).trans ?_
    rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_mul_leadingCoeff_inv ne), Polynomial.natDegree_mul_leadingCoeff_inv _ ne, d, tsub_le_iff_right]
    exact (L.mem_low.1 hf m).trans (by linarith)
  refine ⟨_, ⟨_, hg, rfl⟩, f - L.a.2 z * PowerSeries.mk fun m => coeff m f / p, ?_, rfl⟩
  rw [mul, ← sub_sub]
  refine Submodule.sub_mem _ (L.mem_low.2 fun m => ?_) (tail_low hg)
  rw [map_sub, coeff_C_mul, coeff_mk, ← EuclideanDomain.mod_eq_sub_mul_div, ← d]
  exact (Polynomial.natDegree_mod_lt _ (by omega)).le.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem steady_U : Steady (L.LocalPieceFiltration M) (L.toU M L.a) 1 := Steady.prod (.of_const fun _ => le_rfl) (.pi steady_line)

theorem steady_E (z : L.Z) : Steady (L.LineProdTopFiltration M) (L.α M z (L.toU M L.a)) 1 := Steady.prod (steady_line z) (.of_const fun _ => le_rfl)

variable (L) in
theorem exists_size (B j : ℕ) : ∃ s, ∀ Q > 0, Dim (L.LocalPieceFiltration (B * Q) (j * Q)) (s * Q ^ 2) ∧ Dim (L.LineProdTopFiltration (B * Q) (j * Q)) (s * Q ^ 2) ∧
    Dim (⊤ : Submodule k (_ ⧸ box k Q ((L.κ + 1) * (B * Q)))) (s * Q ^ 2) := by
  let r := (L.κ + 1) * B
  let s := B * (L.Λ.card * j + L.Λ.card * L.κ * B + 1)
  refine ⟨(r * (r + 1) + Fintype.card L.Z * s) ⊔ (s + B * r) ⊔ r, fun Q l => ?_⟩
  have le (a : ℕ) : a * Q ≤ a * Q * Q := Nat.le_mul_of_pos_right _ l
  have line : Dim (L.lineFilt (B * Q) (j * Q)) (s * Q ^ 2) := (dim_jet _ (L.Λ.card * (j * Q)) _).mono (by unfold s; linarith [le B])
  refine ⟨(Dim.prod (dim_jet 1 0 _) line.pi).mono ?_, (line.prod (dim_box _)).mono ?_, (dim_box _).mono ?_⟩
  · exact le_trans (by unfold r; linarith [le ((L.κ + 1) * B)]) (Nat.mul_le_mul_right _ (le_sup_of_le_left le_sup_left))
  · exact le_trans (by unfold r; linarith) (Nat.mul_le_mul_right _ (le_sup_of_le_left le_sup_right))
  · exact le_trans (by unfold r; linarith) (Nat.mul_le_mul_right _ le_sup_right)

end Lines

namespace Cover

open Lines

variable {L : Lines k} (Y : Cover L) [Nonempty Y.G] (p e : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

instance : Nontrivial Y.O := (Y.cur (Classical.arbitrary _)).domain_nontrivial

def frob : Y.Cut (iterateFrobeniusEquiv k p e) →ₐ[k] Y.O ⧸ Ideal.span {Y.a ^ p ^ e} :=
  haveI := charP_of_injective_algebraMap' k (A := Y.O) p
  Y.liftAlg _ ((Ideal.Quotient.mk _).comp (iterateFrobenius Y.O p e)) ((eq_zero_iff_dvd ..).2 dvd_rfl) (by simp [iterateFrobenius_def, iterateFrobeniusEquiv_def])

theorem frob_toCut (f) : Y.frob p e (Y.toCut _ f) = mkₐ k _ (f ^ p ^ e) := rfl

variable {Y}

def Dual.net (D : Y.Dual) (large : 3 * D.c < p ^ e) (b : ℕ) :
    Net (Y.filt.veronese (p ^ e)) (mkₐ k _) (Y.frob p e) Y.G (L.Z × L.Λ) (Jet k ((L.κ + 1) * (b + 1))) b :=
  letI M := (b + 1) * p ^ e
  have lt : b * p ^ e + 3 * D.c < M := by unfold M; linarith
  { U := .of k (L.U M)
    E := .of k (L.E M)
    T := .of k (_ ⧸ box k (p ^ e) ((L.κ + 1) * M))
    J := .of k (_ ⧸ box k (p ^ e) ((L.κ + 1) * M))
    FU := (L.LocalPieceFiltration M).veronese (p ^ e)
    FE := (L.LineProdTopFiltration M).veronese (p ^ e)
    σ i := Y.σ i.1 i.2
    res g := (L.toU M).comp (Y.ev g)
    α i := L.α M i.1
    β i := L.β M i.1 i.2
    res_mem g _ f h := mem_localPieceFiltration.2 ⟨_, h g, ((ev_near f 0).1 g).1, rfl⟩
    edge_mem i j u hu := by
      obtain ⟨x, h, -, rfl⟩ := mem_localPieceFiltration.1 hu
      exact ⟨⟨⟨_, h i.1, rfl⟩, trivial⟩, ⟨shift i.2.1 (x.2 i.1), L.mem_low.2 (by simpa using L.mem_low.1 (h i.1)), rfl⟩, trivial⟩
    edge i g f := α_eq_β.2 ⟨(ev_near f M).2 g i.1 i.2, ((ev_near f M).1 _).2 _⟩
    inj f h z := D.eq_zero (M := M) h (by omega) fun g => sub_zero (Y.ev g f) ▸ toU_eq.1 ((z g).trans (map_zero _).symm)
    surj j l u h H := by
      choose x a b c using fun g => mem_localPieceFiltration.1 (h g)
      obtain rfl := funext c
      have H (z c g) := α_eq_β.1 (H (z, c) g)
      obtain ⟨c, hc⟩ := Finset.card_pos.1 (L.natDegree ▸ Polynomial.le_natDegree_of_ne_zero (L.coeff_one ▸ one_ne_zero))
      obtain ⟨f, m, E⟩ := D.lefschetz_property (M := M) (φ := x) p ⟨fun g => ⟨b g, fun z => by simpa using (H z ⟨c, hc⟩ ((Y.σ z ⟨c, hc⟩).symm g)).2⟩, fun g z c => (H z c g).1⟩ a
        (by have := Nat.mul_le_mul_right (p ^ e) l; omega)
      exact ⟨f, m, fun g => (toU_eq.2 (E g)).symm⟩
    cut := L.node M 0 (p ^ e)
    jet g := Ideal.quotientMapₐ _ ((across 0).comp ((AlgHom.fst ..).comp (Y.ev g))) <| (Ideal.span_singleton_le_iff_mem _).2 fun m l =>
      X_pow_dvd_iff.2 fun i _ => by
        have : (Y.ev g (Y.a ^ p ^ e)).1 = C (.X ^ p ^ e) * L.b.1 ^ p ^ e := by simp [Lines.a, t]; ring
        exact (coeff_across (f := (Y.ev g _).1) ..).trans (by rw [this, coeff_C_mul, Polynomial.taylor_zero, Polynomial.coeff_X_pow_mul']; simp [l.not_ge])
    jet_eq _ _ := rfl
    toJ := .id k _
    detects f h z := by
      obtain ⟨_, E⟩ := D.exists_eq (Q := p ^ e) h fun g i l => Polynomial.X_pow_dvd_iff.2 fun m hm => by
        have : across 0 (Y.ev g f).1 ∈ box k _ _ := eq_zero_iff_mem.1 (z g)
        simpa using X_pow_dvd_iff.1 (this m hm) i (l.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)))
      exact (eq_zero_iff_dvd ..).2 ⟨_, E⟩
    toA g := (mkₐ k _).comp (Y.liftAlg _ ((PowerSeries.map (iterateFrobenius k p e)).comp (Y.cur g)) (by simp) (by simp))
    ofA := Jet.map (.comp ⟨C, fun _ => PowerSeries.algebraMap_apply.symm⟩ (PowerSeries.expand (p ^ e) (by omega))) _ fun m _ => by
      change _ ∣ coeff m (C (PowerSeries.expand (R := k) (p ^ e) (by omega) X) ^ ((L.κ + 1) * (b + 1)))
      rw [← map_pow, coeff_C, expand_X, ← pow_mul]
      split
      exacts [pow_dvd_pow _ (by unfold M; linarith), dvd_zero _]
    ofA_toA g := (Y.toCut_surjective _).forall.2 fun f => Ideal.Quotient.eq.2 fun m l => by
      have := charP_of_injective_algebraMap' k (A := k⟦X⟧) p
      change _ ∣ coeff m (C (PowerSeries.expand (p ^ e) (by omega) (PowerSeries.map (iterateFrobenius k p e) (Y.cur g f))) - across 0 (Y.ev g (f ^ p ^ e)).1)
      rw [map_sub, coeff_C, map_pow, Prod.pow_fst, map_pow, coeff_frobenius]
      obtain rfl | n := eq_or_ne m 0
      · exact X_pow_dvd_iff.2 fun i _ => by
          simp only [ite_true, dvd_zero, Nat.zero_div, map_sub, coeff_frobenius, coeff_expand, coeff_across, coeff_map, coeff_curveRestriction, Polynomial.taylor_zero,
            iterateFrobenius_def, sub_self]
      · simp [n, Nat.not_dvd_of_pos_of_lt n.bot_lt l] }

theorem Dual.steady_net (D : Y.Dual) (large : 3 * D.c < p ^ e) (b : ℕ) : letI N := D.net p e large b
    (∀ g, Steady N.FU (N.res g (Y.a ^ p ^ e)) 3) ∧ (∀ i g, Steady N.FE (N.β i (N.res g (Y.a ^ p ^ e))) 3) ∧ ∀ x, Steady (N.FU.map N.cut) x 3 := by
  have a (M g) : L.toU M L.a ∈ L.LocalPieceFiltration M 1 := mem_localPieceFiltration.2 ⟨_, Y.a_F g, ((ev_near Y.a 0).1 g).1, rfl⟩
  have U (M g) : Steady ((L.LocalPieceFiltration M).veronese (p ^ e)) (L.toU M (Y.ev g (Y.a ^ p ^ e))) 3 := by
    rw [map_pow, map_pow, ev_a]
    exact steady_U.veronese (m := 2) (a M g) (by omega)
  have E (M z g) : Steady ((L.LineProdTopFiltration M).veronese (p ^ e)) (L.α M z (L.toU M (Y.ev g (Y.a ^ p ^ e)))) 3 := by
    rw [map_pow, map_pow, map_pow, ev_a]
    exact (steady_E z).veronese (m := 2) ⟨(a M g).2 z trivial, trivial⟩ (by omega)
  have T (M Q j) : ((L.LocalPieceFiltration M).veronese Q).map (L.node M 0 Q) (j + 1) ≤ ((L.LocalPieceFiltration M).veronese Q).map (L.node M 0 Q) j := by
    rintro _ ⟨x, h, rfl⟩
    exact ⟨(x.1, 0), ⟨h.1, fun _ _ => Submodule.zero_mem _⟩, rfl⟩
  exact ⟨fun g => by dsimp only [net]; exact U _ g, fun i g => by rw [← Net.edge]; dsimp only [net]; exact E _ i.1 _, fun _ => .of_const (by dsimp only [net]; exact T _ _)⟩

theorem Dual.dim_net (D : Y.Dual) (large : 3 * D.c < p ^ e) (b : ℕ) : letI N := D.net p e large b; letI s := (L.exists_size (b + 1) b).choose * (p ^ e) ^ 2
    (∀ j, Module.Finite k (N.FU j) ∧ Module.Finite k (N.FE j)) ∧ Dim (N.FU b) s ∧ Dim (N.FE b) s ∧ Dim (⊤ : Submodule k N.J) s := by
  have size (j) := (L.exists_size (b + 1) j).choose_spec (p ^ e) (by omega)
  have U (j) : Dim ((D.net p e large b).FU j) ((L.exists_size (b + 1) j).choose * (p ^ e) ^ 2) := by dsimp only [net, Filt.veronese]; exact (size j).1
  have E (j) : Dim ((D.net p e large b).FE j) ((L.exists_size (b + 1) j).choose * (p ^ e) ^ 2) := by dsimp only [net, Filt.veronese]; exact (size j).2.1
  exact ⟨fun j => ⟨(U j).1, (E j).1⟩, U b, E b, by dsimp only [net]; exact (size b).2.2⟩

end Cover

end

end ArthurParameters.Spectator.Surface
