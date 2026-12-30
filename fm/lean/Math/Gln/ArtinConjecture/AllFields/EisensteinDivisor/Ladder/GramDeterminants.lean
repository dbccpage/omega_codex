import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.GramDeterminants.Forms
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ConsecutiveSteps
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S T : F.Lev}

namespace GramDeterminants
variable {B J : Type} [CommRing B] [Fintype J] [DecidableEq J]

def e0M (g h : Option (Levi n) → Mat n R) : R :=
  onRel (fun (y : Mat n R) (a : Levi n) => y a.1.1 a.1.2) (fun y y' => Cone.cross (t := (0 : R)) ⟨y⟩ ⟨y'⟩) g h

theorem map_e0M (f : R →+* B) (g h : Option (Levi n) → Mat n R) : f (e0M g h) = e0M (fun i => (g i).map f) fun i => (h i).map f := by
  have (g : Option (Levi n) → Mat n R) (i) : f (rel (fun (y : Mat n R) (a : Levi n) => y a.1.1 a.1.2) g i) =
      rel (fun (y : Mat n B) (a : Levi n) => y a.1.1 a.1.2) (fun i => (g i).map f) i := by
    rw [rel, rel, f.map_det]; congr 1; ext j (_ | a) <;> simp
  simp [e0M, onRel, this, Cone.cross, apply_ite f]

theorem derivation_e0M_eq_self (ξ : Derivation ℤ R R) (col) (g h : Option (Levi n) → Mat n R) (hg : ∀ a i l, ξ (g a i l) = edge col (g a) i l)
    (hh : ∀ a i l, ξ (h a i l) = edge col (h a) i l) : ξ (e0M g h) = e0M g h := by
  have z {g : Option (Levi n) → Mat n R} (hg : ∀ a i l, ξ (g a i l) = edge col (g a) i l) (i) :
      ξ (rel (fun (y : Mat n R) (a : Levi n) => y a.1.1 a.1.2) g i) = 0 := by
    rw [rel, Matrix.det_apply', map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [ξ.leibniz, der_prod]; · simp
    rintro (_ | ⟨⟨i, l⟩, e⟩)
    · simp [apply_ite ξ]
    · refine (hg _ _ _).trans (if_neg ?_)
      unfold Same at e; cases col <;> grind
  have c (a b) : ξ (Cone.cross (t := (0 : R)) ⟨g a⟩ ⟨h b⟩) = Cone.cross (t := (0 : R)) ⟨g a⟩ ⟨h b⟩ := by
    simp only [Cone.cross, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases hi : i = .last _ <;> by_cases hl : l = .last _ <;> cases col <;>
      simp [hg, hh, edge, Same, hi, hl, eq_comm (a := Fin.last _), mul_comm]
  simp [e0M, onRel, z hg, z hh, c]

abbrev LowerGramIndex (n : ℕ) := Bool × Bool × Option (Levi (n + 1))
def lowerGramDet (k : Bool) (y : LowerGramIndex n → Mat (n + 1) R) : R :=
  (if k then -1 else 1 : ℤ) • e0M (fun i => y (!k, false, i)) fun i => y (!k, true, i)
theorem map_lowerGramDet (f : R →+* B) (k) (y : LowerGramIndex n → Mat (n + 1) R) : f (lowerGramDet k y) = lowerGramDet k fun a => (y a).map f := by
  rw [lowerGramDet, map_zsmul, map_e0M, lowerGramDet]
theorem ev_lowerGramDet (k) (y : LowerGramIndex n → Mat (n + 1) R) :
    ev (fun a : LowerGramIndex n × Full (n + 1) => y a.1 a.2.1 a.2.2) (lowerGramDet k fun a => .of fun i l => .X (a, i, l)) = lowerGramDet k y := by
  rw [map_lowerGramDet]; congr 1; ext; simp

variable (n) in
def low : Shape n (LowerGramIndex n) Bool where
  G k := lowerGramDet k fun a => .of fun i l => .X (a, i, l)
  h k := (Matrix.of fun i j => MvPolynomial.X ((k, false, i), (k, true, j))).det
  w := 1
  weight ξ y col h k := by rw [ev_lowerGramDet, lowerGramDet, map_zsmul, derivation_e0M_eq_self ξ col _ _ (fun _ => h _) fun _ => h _, Nat.cast_one, one_mul]

variable (n) in
def high : Shape n (Bool × Option (Full (n + 1))) Unit :=
  ⟨1, fun _ => (Matrix.of fun i j => MvPolynomial.X ((false, i), (true, j))).det, 0, by simp⟩

variable {σ : Site Th n A S} (a : σ.Arc) (H : Hyp Th n)

theorem arc_det {Λ : Type} (u : Λ → F.G) (g h : Option J → Λ) :
    a.arc (ev (fun b : Λ × Λ => a.tr (u b.1 * u b.2)) (Matrix.of fun i j => MvPolynomial.X (g i, h j)).det) =
      gram a.T (fun i => u (g i)) fun i => u (h i) := by
  rw [RingHom.map_det, RingHom.map_det, gram]; congr 1; ext1 i j; simp [Site.Arc.T]

theorem arc_low (u k) : a.arc ((low n).fn a u k) = gram a.T (fun i => u (k, false, i)) fun i => u (k, true, i) := arc_det ..
theorem arc_high (u k) : a.arc ((high n).fn a u k) = gram a.T (fun i => u (false, i)) fun i => u (true, i) := arc_det ..

include H
theorem ord_low (u k) : σ.t ^ 1 ∣ (low n).fn a u k := by
  obtain ⟨_, h⟩ := gram_levi (n + 1)
  rw [← a.dvd_iff H, arc_low, pow_one, PowerSeries.X_dvd_iff]
  exact (h a.x a.T (a.isArc H (m := 0) ⟨by simp, by simp⟩).const _ _).1

theorem lead_low (q : Quad (n + 1) F.G) :
    a.ι ((low n).lead a (fun b => q b.1 b.2.1 b.2.2) 1) = phi a.x (fun g h => PowerSeries.coeff 1 (gram a.T g h)) q := by
  have this (u k) : a.ι (σ.Γ.c ((low n).co σ u k)) = (if k then -1 else 1 : ℤ) • e0 a.x (fun i => u (!k, false, i)) fun i => u (!k, true, i) := by
    rw [show (low n).co σ u k = _ from ev_lowerGramDet k fun b => flat σ.𝒜.P.t (σ.𝒜.P.x (u b)).y, ← RingHom.comp_apply, map_lowerGramDet]
    simp only [← a.x_eq]; rfl
  simp [Shape.lead, this, ← a.coeff_eq H (ord_low a H _ _), arc_low, phi]; ring

omit H in
theorem low_indep (G : (low n).Good Th 1 e p) (U : Quo σ p) {f : Full (n + 1) ⊕ LowerGramIndex n → F.G} {d} (hf : EisensteinLadder.Indep U.tame U.x f d)
    (hd : d ≠ 0) : σ.IsSym e p ((low n).lead a (f ∘ .inr) 1) 0 := by
  obtain ⟨T, τ, b, V, ℓ, δ, π, hℓ, ind, eq, ne, le, back⟩ := G.exists_up a (L := LowLetters (n + 1)) <|
    Sum.elim (f ∘ .inl) (Sum.elim 1 fun b => if b.2.2.2 then 1 else f (.inr (b.1, b.2.1, b.2.2.1)))
  have quad (k s i) : toG S (lowQuad ℓ k s i) = toG S (f (.inr (k, s, i))) := by cases s <;> simp [lowQuad, hℓ]
  choose s hs using fun q : Quad (n + 1) F.G => G.exists_sym b fun b => q b.1 b.2.1 b.2.2
  refine back _ _ _ (fun b => (quad ..).symm) (hs (lowQuad ℓ)) (U.ker.1 ?_)
  obtain ⟨φ, hφ⟩ := V.lift (U.π.comp π) fun _ h => U.ker.2 (le h)
  have down : V.x.push φ = U.x := V.rep.push (fun g => by rw [U.rep, ← eq, map_flat, map_flat]; rfl) φ hφ
  obtain ⟨ψ, hψ⟩ := V.lift ((Ideal.Quotient.mk (.span {(p : τ.Γ.C)})).comp τ.Γ.c) fun _ h =>
    (Ideal.Quotient.eq_zero_iff_dvd _ _).2 ((τ.dvd_c_iff p).2 h)
  let D : Subring (τ.Γ.C × V.B) := RingHom.eqLocus (ψ.comp (.snd _ _)) ((Ideal.Quotient.mk _).comp (.fst _ _))
  let ι : D →+* b.Ω := b.ι.comp ((RingHom.fst _ _).comp D.subtype)
  have inj : Function.Injective ι := (injective_iff_map_eq_zero _).2 fun ⟨⟨r, v⟩, m⟩ h => by
    obtain rfl : r = 0 := (map_eq_zero_iff _ b.inj).1 h
    obtain ⟨s, rfl⟩ := V.surj v
    exact Subtype.ext (Prod.ext rfl (V.ker.2 ((τ.dvd_c_iff p).1 ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 ((hψ s).symm.trans m)))))
  obtain ⟨x, r⟩ := exists_rep τ ((τ.Γ.c.prod V.π).codRestrict D hψ)
    (Subtype.ext (Prod.ext (show τ.Γ.c _ = 0 by simpa using (τ.dvd_c_iff 0).2 (t_mem τ)) (V.ker.2 (t_mem τ))))
  have e1 : x.push ι = b.x := r.push b.x_eq ι fun _ => rfl
  have e2 : x.push ((RingHom.snd _ _).comp D.subtype) = V.x := r.push V.rep _ fun _ => rfl
  choose k hk using id hs
  refine (hφ _).symm.trans (ev_lowQuad_eq_zero ι inj ((RingHom.snd _ _).comp D.subtype) φ x (b.isArc G.hyp (G.cyc τ)).trace
    (e1 ▸ (b.isArc G.hyp (G.cyc τ)).const) (d := p ^ e) (by simp [NeZero.ne p])
    (s := fun q => ⟨(τ.Γ.c (s q) + p * k q, V.π (s q)), (hψ _).trans (Ideal.Quotient.eq.2 (by simp [Ideal.mem_span_singleton]))⟩)
    (fun q => ?_) V.tame (fun q => ?_) (ℓ := ℓ) (δ := V.π δ) (e2 ▸ ind) (by rw [hφ]; exact mt U.ker.1 ne) ?_)
  · rw [e1, ← lead_low b G.hyp, sub_eq_iff_eq_add.1 (hk q)]; simp [ι]; ring
  · rw [e2]; exact G.effaced b (hs q) V fun _ => ⟨_, _, _, rfl⟩
  rw [e2, down]
  refine ⟨Indep.frameDet_ne_zero (𝒟 := U.tame) (fun Y => ?_) hd, fun j => by simp [U.rep.congr (hℓ _)], fun k i j => ?_⟩
  · obtain ⟨ξ, m, h⟩ := hf (Sum.elim Y 0)
    exact ⟨ξ, m, fun a c => by simpa [full, U.rep.congr (hℓ _)] using h (.inl a) c⟩
  · simpa [U.rep.congr (quad _ _ _)] using hf.reg_ne_zero hd (w := [.inr (k, false, i), .inr (k, true, j)]) (by simp) (by simp)

theorem good_low (cyc : Cyc Th n 2) (e) : (low n).Good Th 1 e p := by
  induction e with
  | zero => exact ⟨H, .inl rfl, cyc, fun a => ord_low a H, by simp⟩
  | succ e G =>
    refine { G with dvd := fun a u => ?_ }
    obtain ⟨T, τ, b, V, ℓ, δ, π, hℓ, ind, -, ne, le, back⟩ := G.exists_up a (Sum.elim (1 : Full (n + 1) → _) u)
    simpa [Site.IsSym, pow_succ] using back u _ 0 (fun b => (hℓ (.inr b)).symm) (low_indep b G V ind fun h => ne (le (V.ker.1 h))) (by simp)
end GramDeterminants
open GramDeterminants

theorem phi_eq_zero (H : Hyp Th n) (cyc : Cyc Th n 2) {σ : Site Th n A S} (a : σ.Arc) (g h g' h' : Option (Levi (n + 1)) → F.G) :
    PowerSeries.coeff 1 (gram a.T g h) * e0 a.x g' h' = PowerSeries.coeff 1 (gram a.T g' h') * e0 a.x g h := by
  let q : Quad (n + 1) F.G := fun k s => cond k (cond s h' g') (cond s h g)
  refine sub_eq_zero.1 ((lead_low a H q).symm.trans ((map_eq_zero_iff _ a.inj).2 (by_contra fun z => ?_)))
  have := σ.domain_C.1
  obtain ⟨e, he⟩ := FiniteMultiplicity.of_not_isUnit (a := (p : σ.Γ.C))
    (fun u => (σ.isPrime (.inl rfl)).one_notMem ((σ.dvd_c_iff p).1 u.dvd)) z
  exact he ((good_low H cyc _).dvd a _)

theorem gram_eq_zero (H : Hyp Th n) (laws : Laws Th n) (cyc : ∀ m, Cyc Th n m)
    (lifts : ∀ {F : Fld E} {A} {S : F.Lev} {σ : Site Th n A S} (a : σ.Arc), ∃ r, LiftsBy a.x a.T 2 r)
    {σ : Site Th n A S} (a : σ.Arc) (g h : Option (Full (n + 1)) → F.G) : gram a.T g h = 0 := by
  suffices ∀ m ≥ 2, ∀ {F : Fld E} {A} {S : F.Lev} {σ : Site Th n A S} (a : σ.Arc) (g h : Option (Full (n + 1)) → F.G),
      PowerSeries.X ^ (m + 2 * (n + 1)) ∣ gram a.T g h by
    ext k; exact PowerSeries.X_pow_dvd_iff.1 (this (k + 2) (by omega) a g h) k (by omega)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact fun a => let ⟨_, l⟩ := lifts a; l.gram_dvd le_rfl
  | succ m hm ih =>
    have G : (high n).Good Th (m + 2 * (n + 1)) 0 0 :=
      ⟨H, .inr ⟨rfl, laws⟩, cyc _, fun a u k => by rw [← a.dvd_iff H, arc_high]; exact ih a _ _, by simp⟩
    intro F A S σ a g h
    have key {S : F.Lev} {σ : Site Th n A S} {a : σ.Arc} {u s} (hs : σ.IsSym 0 0 ((high n).lead a u (m + 2 * (n + 1))) s) :
        a.ι (σ.Γ.c s) = PowerSeries.coeff (m + 2 * (n + 1)) (gram a.T (fun i => u (false, i)) fun i => u (true, i)) := by
      rw [← arc_high a u (), a.coeff_eq H (G.ord a u ())]; congr 1
      have this (k) : (high n).co σ u k = 1 := map_one (ev _)
      symm; simpa [Site.IsSym, Shape.lead, this, sub_eq_zero] using hs
    refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
    obtain lt | rfl : k < m + 2 * (n + 1) ∨ k = m + 2 * (n + 1) := by omega
    · exact PowerSeries.X_pow_dvd_iff.1 (ih a g h) k lt
    obtain ⟨T, τ, b, V, ℓ, δ, π, hℓ, ind, -, ne, le, back⟩ := G.exists_up a (L := HighLetters (n + 1)) <|
      Sum.elim 1 fun b => if b.2.2 = 0 then cond b.1 h g b.2.1 else 1
    choose s hs using fun g h : Option (Full (n + 1)) → F.G => G.exists_sym b fun b => cond b.1 h g b.2
    have z {s} : (b.ι.comp τ.Γ.c) s = 0 ↔ s ∈ τ.ideal 0 := by simp [map_eq_zero_iff _ b.inj, ← τ.dvd_c_iff]
    obtain ⟨ι, hι⟩ := V.lift (b.ι.comp τ.Γ.c) fun _ => z.2
    have e : V.x.push ι = b.x := V.rep.push b.x_eq ι hι
    have := apply_highTuple_highTuple_eq_zero n.succ_pos ι ((injective_iff_map_eq_zero _).2 (V.surj.forall.2 fun s => by rw [hι, z, V.ker]; exact id)) V.x
      (T := b.T) (fun m => e ▸ b.isArc H (cyc m τ)) (e ▸ lifts b) hm (s := fun g h => V.π (s g h)) (ih b)
      (fun g h => (hι _).trans (key (hs g h))) V.tame (fun g h => G.effaced b (hs g h) V (by rintro ⟨_ | _, i⟩ <;> simp)) ind
      fun h => ne (le (V.ker.1 h))
    refine (key (back (fun b => cond b.1 h g b.2) _ _ ?_ (hs _ _) (le (V.ker.1 this)))).symm.trans (by simp)
    rintro ⟨_ | _, i⟩ <;> simp [highTuple, hℓ]

end ArtinAllFields.EisensteinLadder
