import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Galois
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.PoleDeterminantForm
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.PoleRows
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
namespace ArtinSoluble.C.Gal
open Z Zeta.Gal Pole Expansion
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {K : LimitField p} {T : Set (Place p)} {z : Place p}

namespace Pole
variable {r : ℕ} {w : Fin (r + 1) → Place p} (R : t.Pres K T w)

noncomputable def rels (l : Dir p (Cl K.toSubgroup T)) : Matrix R.β (R.α ⊕ Fin r) ℤ_[p] :=
  .of fun j => rowOf R (.id _) (fun g => (l (toCl _ T g)).toAdd) 0 1 (R.c j) (el R j)
noncomputable def rowAt (i : Fin (r + 1)) (d : K.toSubgroup → R.α → ℤ_[p]) (x : K.toSubgroup → Fin (r + 1) → K.toSubgroup)
    (l : Dir p (Cl K.toSubgroup T)) (g : 𝔾 p) : R.α ⊕ Fin r → ℤ_[p] :=
  rowOf R (.id _) (fun g => (l (toCl _ T g)).toAdd) i (Lines.inK _ g) (d (Lines.inK _ g)) (x (Lines.inK _ g))

theorem lead_rows (W : Type) [CommRing W] [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W] [DecidableEq (t.Off K)]
    {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] (hA : (p : Λ) ∈ IsLocalRing.maximalIdeal Λ) {χ : K.toSubgroup →* Λˣ}
    (hρ : (MatRep.ofChar χ).IsRep Λ T) (z : ℤ_[p] →+* Λ) (ε : Λ →+* W) (sr : Dir p (Cl K.toSubgroup T) → Λ →+* PowerSeries W)
    (εχ : ∀ g, ε (χ g) = 1) (εz : ∀ a, ε (z a) = algebraMap _ _ a) (s0 : ∀ l a, (sr l a).constantCoeff = ε a)
    (s1 : ∀ l g, Lead 1 (sr l (χ g) - 1) (algebraMap _ _ (l (toCl _ T g)).toAdd))
    {Z} (reps : IsReps K.toSubgroup Z w) (hZ : IsStable K Z) (i) (κ : K.toSubgroup) {d : K.toSubgroup → _} {x : K.toSubgroup → _}
    (dec : ∀ g, IsDec R g (d g) (x g)) {Δ : (t.Off K → 𝔾 p) → _}
    (h : IsGal Λ (.ofChar χ) T Z (κ • w i) Δ) : ∃ u : Wˣ, ∀ l g,
      Lead r (sr l (Δ g)) (u * algebraMap _ _ (fm R.rows (rels R l) (.of fun σ => rowAt R i d x l (g σ)))) := by
  classical
  obtain ⟨n, _, _, D, u, pr, hΔ⟩ := h
  let I := RingHom.ker ε
  have hI (g) : (χ g).1 - 1 ∈ I := by simp [I, εχ]
  have ne : I ≠ ⊤ := RingHom.ker_ne_top _
  have hs := (pr _).mapsTo (RowCoker.rel D)
  obtain ⟨top, low⟩ := generators R z hA hI hZ reps hρ ne pr
  obtain ⟨M, v, ker, hM⟩ := exists_pres R.rows D _ top
  choose V V1 V2 using fun g => symbol_dec R z hA hI hZ reps ne hs i κ (dec (Lines.inK _ g))
  choose E E1 E2 using (symbol_rel R z hA hI hZ reps ne hs).2
  have sm {l : Dir p (Cl K.toSubgroup T)} {n x c} (a) (k : Lead n (sr l x) c) :
      Lead n (sr l (a * x)) (ε a * c) := by
    simpa [s0] using (Lead.zero (sr l a)).mul k
  have near {l : Dir p (Cl K.toSubgroup T)} {a b : R.α ⊕ Fin r → Λ} {j c} (k : a - b ∈ fil R.α r I 1) (h : Lead (wt j) (sr l (b j)) c) :
      Lead (wt j) (sr l (a j)) c := by
    rw [← sub_add_cancel a b, Pi.add_apply, map_add, ← zero_add c]
    have le : I ≤ (Ideal.span {PowerSeries.X}).comap (sr l) := fun x hx =>
      Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 ((s0 _ _).trans hx))
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 ((Ideal.span_singleton_pow _ _).le (Ideal.le_comap_pow _ _ (Ideal.pow_right_mono le _ (k j trivial))))
    exact lead_add ⟨.X * b, by rw [hb]; ring, by simp⟩ h
  have lr (l : Dir p (Cl K.toSubgroup T)) (i g c x j) : Lead (wt j) (sr l (rowOf R z (fun g => (χ g).1 - 1) i g c x j))
      (algebraMap _ W (rowOf R (.id _) (fun g => (l (toCl _ T g)).toAdd) i g c x j)) := by
    have b (g) := s1 l g
    rcases j with a | j
    · exact ⟨_, (one_mul _).symm, by simp [rowOf, s0, εz]⟩
    by_cases e : j.succ = i
    · simpa [rowOf, e, ← sub_eq_add_neg] using lead_add (b (x i)) ((Lead.zero (-1)).mul (b g))
    · simpa [rowOf, e] using b (x j.succ)
  let δ (y : Dir p (Cl K.toSubgroup T) × (t.Off K → 𝔾 p)) := algebraMap _ W (fm R.rows (rels R y.1) (.of fun σ => rowAt R i d x y.1 (y.2 σ)))
  have key {M : Matrix R.β _ _} (A : Matrix R.β R.β Λ)
      (k : ∀ i, M i - ∑ j, A i j • row R z χ j ∈ fil R.α r I 1) (l g) :
      Lead r (sr l (fm R.rows M (.of fun σ => V ((g : t.Off K → 𝔾 p) σ)))) ((A.map ε).det * δ (l, g)) := by
    rw [show δ (l, g) = fm R.rows ((rels R l).map (algebraMap _ W)) (.map (.of fun σ => rowAt R i d x l (g σ)) (algebraMap _ W)) by
      rw [fm, ← Matrix.fromRows_map]; exact RingHom.map_det .., ← detForm_mul_left, fm, fm, RingHom.map_det]
    refine Eq.subst (motive := fun n => Lead n _ _) (by simp : ∑ j : R.α ⊕ Fin r, wt j = r) (lead_det fun a j => ?_)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id]
    rcases R.rows a with a | a
    · refine near (k a) ?_
      rw [Finset.sum_apply, map_sum, Matrix.fromRows_apply_inl, Matrix.mul_apply]
      refine Finset.sum_hom_rel (r := Lead (wt j)) lead_zero fun k _ _ => lead_add (sm _ ?_)
      simpa [rowOf, row, rels] using lr l 0 1 (R.c k) (el R k) j
    · exact near (V1 (g a)) (lr ..)
  choose a ha b hb e using fun i => Submodule.mem_sup.1 (low (M i) ((ker _).2 ⟨Pi.single i 1, Matrix.single_one_vecMul ..⟩))
  choose A hA using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 (ha i)
  have k1 := key (M := M) (.of A) fun i => by rw [← e, ← hA]; exact (add_sub_cancel_left _ (b i)).symm ▸ hb i
  choose C hC using fun j => (ker (row R z χ j - E j)).1 (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 (E2 j).symm)
  have k2 := key (M := Matrix.of C * M) 1 fun i => by
    rw [show (Matrix.of C * M) i = _ from hC i]; simpa [Matrix.one_apply] using E1 i
  simp only [detForm_mul_left, Matrix.map_one _ (map_zero ε) (map_one _), Matrix.det_one, one_mul] at k2
  obtain ⟨c, hc⟩ := DetForm.exists_unit (w := δ) ⟨((Matrix.of A).map ε).det, fun _ => rfl⟩
    ⟨_, fun y => (k2 y.1 y.2).unique (sm (Matrix.of C).det (k1 y.1 y.2))⟩
  refine ⟨(v.isUnit.map ε).unit * c, fun l g => ?_⟩
  rw [hΔ, hM _ (.of fun σ => V (g σ)) (by exact funext fun σ => V2 (g σ)), Units.val_mul, mul_assoc]
  exact sm v.1 (hc (l, g) ▸ k1 l g)
end Pole

theorem lead_gal (W : Type) [CommRing W] [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W] [DecidableEq (t.Off K)]
    (hT : IsLevel K T) {r : ℕ} {w : Fin (r + 1) → Place p} (hw : t.IsEtale K T w) (R : t.Pres K T w)
    (hZ : IsStable K (T \ above p t.conn)) (hz : z ∈ T \ above p t.conn) {Δ : (t.Off K → 𝔾 p) → _}
    (h : IsGal (Iwasawa W (Cl K.toSubgroup T)) (.ofChar (universalChar W K.toSubgroup T)) T (T \ above p t.conn) z Δ) :
    ∃ u : Wˣ, ∀ l, ∃ Δ₀ : _ → ℤ_[p], (∀ g, Expansion.Lead r (ser (Iwasawa.aug W _) l (Δ g)) (u * algebraMap _ _ (Δ₀ g))) ∧
      ∀ (κ : Type) [Field κ] (f : PadicAlgCl p →+* κ) (c : t.Off K → 𝔾 p →₀ κ),
        (∀ σ (m : Dir p (Cl K.toSubgroup T)),
          let y (g : 𝔾 p) := (m (toCl _ T (Lines.inK _ g))).toAdd • (1 : PadicAlgCl p)
          val (c σ) (f ∘ y) = f (P.wtHom (y ∘ decAt B σ.1.out) 1)) →
        (∀ σ : t.Off K, P.wtHom (fun s => (l (toCl _ T (Lines.inK _ (decAt B σ.1.out s)))).toAdd • (1 : PadicAlgCl p)) 1 = 0) →
        app (fun g => f (Δ₀ g • 1)) c = f (R.det l) := by
  have reps : IsReps K.toSubgroup (T \ above p t.conn) w :=
    { mem := hw.mem, surj := fun v hv => (hw.bij v hv).exists
      inj := fun i j g hg k => (hw.bij _ (hw.mem j)).unique ⟨g, hg, k⟩ ((w j).mem_prime_self _) }
  obtain ⟨i, k, hk, rfl⟩ := reps.surj z hz
  choose d x dec using exists_dec R
  have := Classical.decEq R.β
  have := Lev.zpFinite hT.toIsPrimeSet
  obtain ⟨u, hu⟩ := lead_rows R W (PComplete.mem_maximalIdeal p _) (Lev.isRep (K := K) W T) ((algebraMap W _).comp (algebraMap ℤ_[p] W))
    (Iwasawa.aug W _).toRingHom (ser (Iwasawa.aug W _)) (by simp) (by simp) (by simp)
    (fun l g => by simpa using lead_bin (W := W) (R := W) (l (toCl _ T g))) reps hZ i ⟨k, hk⟩ dec h
  refine ⟨u, fun l => ⟨_, hu l, fun κ _ f c hc hl => ?_⟩⟩
  let F := (f.comp (algebraMap ℚ_[p] _)).comp (algebraMap ℤ_[p] ℚ_[p])
  have hF (a : ℤ_[p]) (y) : f (a • y) = F a * f y := by rw [Algebra.smul_def, map_mul]; rfl
  let U := rowAt R i d x l
  let V : Matrix _ _ κ := .of fun σ j => val (c σ) fun g => F (U g j)
  let S : Matrix _ (R.α ⊕ Fin r) κ := .fromCols (.of fun σ a => f (R.sen σ a)) 0
  have comb (σ) : ∃ a, a ᵥ* (rels R l).map F = (V - S) σ := exists_comb _ _ _ fun y hy => by
    let a : Fin (r + 1) → ℤ_[p] := Fin.cons 0 fun j => y (.inr j)
    obtain ⟨m, m1, m2⟩ := exists_dir R dec l (fun j => y (.inl j)) a
      (fun j => by simpa [rels, rowOf, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, a] using congrFun hy j) (a i)
    have e (g) : (m (toCl _ T (Lines.inK _ g))).toAdd = ∑ j, U g j * y j := by
      rw [m2]; dsimp only [U]
      refine i.cases ?_ fun i => ?_
      all_goals simp [rowAt, rowOf, Fin.sum_univ_succ, a, sub_mul, add_sub_assoc]
    have := (hc σ m).trans (congrArg f (R.wt σ m))
    simp only [m1, sub_smul, Finset.sum_sub_distrib, mul_comm _ (a i), mul_smul, ← Finset.smul_sum, ← R.wt σ l, hl, smul_zero, sub_zero, e] at this
    change ∑ j, F (y j) * (V σ j - S σ j) = 0
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    refine Eq.trans ?_ (this.trans (by simp [S, hF]))
    simp only [V, Matrix.of_apply, val, Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply, hF, map_one, mul_one, map_sum, map_mul,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  choose C hC using comb
  have := detForm_mul_add R.rows (.of C) ((rels R l).map F) S
  rw [show Matrix.of C * (rels R l).map F = V - S from funext hC, sub_add_cancel, detForm_eq_det_fromRows] at this
  rw [app_det (D := ((rels R l).map F).submatrix id R.rows.symm) (fun g j => F (U g (R.rows.symm j))) fun g => by
    rw [hF, map_one, mul_one, detForm_eq_det_fromRows, F.map_det]; congr 1; ext (_ | _) _ <;> rfl, Typ.Pres.det, f.map_det]
  refine (congrArg Matrix.det ?_).trans (this.trans (congrArg Matrix.det ?_))
  · ext (a | a) b <;> simp [V, val, Finsupp.linearCombination_apply, Finsupp.sum]
  · ext a b
    obtain ⟨a | a, rfl⟩ := R.rows.symm.surjective a <;> cases b <;> simp [rels, rowOf, S, hF, el]

end ArtinSoluble.C.Gal
