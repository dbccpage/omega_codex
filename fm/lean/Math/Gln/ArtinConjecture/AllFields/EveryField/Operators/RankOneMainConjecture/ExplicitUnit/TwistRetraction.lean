import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Diagonal
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.EF.MC.ExplicitLocalUnit
open scoped Classical Matrix PowerSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter IsLocalRing Iwasawa
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open Gal (wildLev)
open scoped An Det
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : L.Base p} {F : Fld E} [B.Over F.G] {t : Bool} {X S T : F.Lev} {R W G H : Type} [CommRing R] [IsCNL R] [PComplete p R]
  [CommRing W] [IsCNL W] [PComplete p W] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
open Companions₂ (Retr)

structure IsTwistedPushforward (a : G → R) (φ : G → H) (Φ : Iwasawa R G →+* Iwasawa R H) : Prop where
  loc : IsLocalHom Φ
  alg : ∀ r, Φ (algebraMap R _ r) = algebraMap R _ r
  grp : ∀ g, Φ (of R g) = algebraMap R _ (a g) * of R (φ g)

abbrev Near (η : G →* Rˣ) : Prop := ∀ g, (η g).1 - 1 ∈ maximalIdeal R

theorem Near.inv {η : G →* Rˣ} (h : Near η) : Near η⁻¹ := fun g => by simpa only [map_inv, MonoidHom.inv_apply] using h g⁻¹

theorem Near.mul {η ξ : G →* Rˣ} (h : Near η) (k : Near ξ) : Near (η * ξ) := fun g => by
  simpa only [mul_sub_one, sub_add_sub_cancel, MonoidHom.mul_apply, Units.val_mul] using add_mem (Ideal.mul_mem_left _ (η g).1 (k g)) (h g)

section
include p
theorem exists_sh {η : G →* Wˣ} (h : Near η) (f : W →+* R) (l : ∀ a, IsUnit (f a) → IsUnit a) (φ : G →* H) : ∃ Φ, IsTwistedPushforward (fun g => f (η g)) φ Φ :=
  (Det.exists_hom (p := p) (algebraMap R (Iwasawa R H)) (by simp) ((Units.map ((algebraMap R (Iwasawa R H)).comp f).toMonoidHom).comp η * (univChar R H).comp φ)
    fun g u => h g (l _ (by simpa using u.map (aug R H)))).imp fun _ h => ⟨h.1, h.2.1, h.2.2⟩

theorem sh_tw {η : G →* Rˣ} (h : Near η) : IsTwistedPushforward (fun g => algebraMap R (𝕆 R) (η g)) (fun g => g) (tw η) :=
  have k := Det.tw_spec h
  ⟨Det.isLocal (p := p) k.2.2 (by simp [k.1]), k.1, k.2.1⟩

theorem loc_ext {φ ψ : Iwasawa R G →+* W} [IsLocalHom φ] (a : ∀ r, φ (algebraMap R _ r) = ψ (algebraMap R _ r)) (b : ∀ g, φ (of R g) = ψ (of R g)) : φ = ψ :=
  Det.hom_ext (p := p) (fun g => by simpa only [map_sub, map_one] using map_nonunit φ _ (Det.of_sub (p := p) g)) a b

theorem IsTwistedPushforward.comp_inc {η : G → R} {φ : G → H} {Φ Ψ} (h : IsTwistedPushforward (fun g => algebraMap R (𝕆 R) (η g)) φ Φ) (k : IsTwistedPushforward (fun g => PowerSeries.C (η g)) φ Ψ) : Φ.comp (inc R G) = (inc R H).comp Ψ :=
  have := h.loc
  Det.hom_ext (p := p) (fun g => by simpa only [RingHom.map_sub, RingHom.map_one, RingHom.comp_apply, inc, mapCoeff_of] using map_nonunit Φ _ (Det.of_sub (p := p) g))
    (by simp [inc, h.alg, k.alg]) (by simp [inc, h.grp, k.grp])
end

theorem unit_C (a : R) (h : IsUnit (PowerSeries.C a)) : IsUnit a := by simpa using h.map PowerSeries.constantCoeff

theorem const_change {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {σ : Type} [Fintype σ] [DecidableEq σ] (hp : p ≠ 2) {f : W →+* R} {r : MatRep K.fixingSubgroup Unit W} {j}
    (e₀ : AtEdge f r) {a : σ → _} (ha : IsPos t j f r a) {r'} (er : r.map (algebraMap W (Iwasawa W G)) = r') (e : AtEdge (mapCoeff G f) r') {c : σ → _}
    (hc : IsPos t ((algebraMap W _).comp j) (mapCoeff G f) r' c) (cs : ∀ i g, ∃ y, c i g = algebraMap R _ y) :
    ∃ M : Matrix σ σ R, IsUnit M.det ∧ ∀ i, (c i).on (mapCoeff G f) r' = ∑ l, algebraMap R (Iwasawa R G) (M i l) • ((a l).map (algebraMap R _)).on (mapCoeff G f) r' := by
  subst er
  have lo (A : Type) [CommRing A] [IsCNL A] [PComplete p A] : IsLocalHom (aug A G).toRingHom := Det.isLocal (p := p) (by simp) (by simp)
  have := lo W; have := lo R
  have sq : (algebraMap R (Iwasawa R G)).comp f = (mapCoeff G f).comp (algebraMap W _) := RingHom.ext fun _ => by simp
  have k := hc.map (f' := f) hp e (aug W G).toRingHom (aug R G).toRingHom (Det.hom_ext (p := p) (by simp) (by simp) (by simp))
  rw [show (r.map (algebraMap W (Iwasawa W G))).map (aug W G).toRingHom = r from MonoidHom.ext fun _ => Matrix.ext fun _ _ => (aug W G).commutes _,
    show (aug W G).toRingHom.comp ((algebraMap W _).comp j) = j from RingHom.ext fun _ => (aug W G).commutes _] at k
  obtain ⟨M, u, h⟩ := Det.exists_change (k e₀).1 fun i => (ha.isForm_iff hp e₀).1 ((k e₀).form i)
  refine ⟨M, u, fun i => ?_⟩
  have m := Det.matrix_eq ha.1 _ sq rfl (h i)
  rw [show ((c i).map (aug R G).toRingHom).map (algebraMap R _) = c i from Finsupp.ext fun g => (cs i g).elim fun _ e => by simp [Form.map, e]] at m
  exact m (((ha.map hp e₀ _ _ sq e).isForm_iff hp e).1 (hc.form i))

theorem change_off {O : Type} [CommRing O] {ι : O →+* R} {f : W →+* R} {ρ : MatRep F.G Unit W} (rep : ρ.IsRep W T.set) (ne : (tames T).Nonempty) (Ω : W →+* W) [IsLocalHom Ω] {u : B.PrimesAboveP F.K}
    {c d : Conds B F Unit R} (pos : ∀ v, AtEdge f (cpt (ρ.map Ω) v) ∧ IsCond f (cpt (ρ.map Ω) v) (d v))
    (off : ∀ v ≠ u, IsCond f (cpt (ρ.map Ω) v) (c v) ∧ ∃ M : Matrix (Half v × Unit) (Half v × Unit) O, IsUnit M.det ∧
      ∀ i, (d v i).on f (cpt (ρ.map Ω) v) = ∑ l, ι (M i l) • (c v l).on f (cpt (ρ.map Ω) v)) :
    ∃ a y, IsUnit a ∧ IsUnit y ∧ xi f (ρ.map Ω) T d = ι y * (f a * xi (f.comp Ω) ρ T (Function.update c u (d u))) := by
  obtain ⟨w, hw⟩ := xi_map (B := B) rep ne Ω
  have key (v : B.PrimesAboveP F.K) : IsCond f (cpt (ρ.map Ω) v) (Function.update c u (d u) v) ∧ ∃ M : Matrix (Half v × Unit) (Half v × Unit) O, IsUnit M.det ∧
      ∀ i, (d v i).on f (cpt (ρ.map Ω) v) = ∑ l, ι (M i l) • (Function.update c u (d u) v l).on f (cpt (ρ.map Ω) v) := by
    obtain rfl | ne := eq_or_ne v u
    · rw [Function.update_self]
      exact ⟨(pos v).2, 1, by simp, fun i => by simp [Matrix.one_apply]⟩
    rw [Function.update_of_ne ne]; exact off v ne
  choose cy M un hM using key
  refine ⟨_, _, w.isUnit, IsUnit.prod_univ_iff.2 un, ?_⟩
  rw [xi_change (rep.localHom Ω) ne (fun v => (pos v).1.regular) (fun v => ι.mapMatrix (M v)) hM, hw _ f _ fun v => (cy v).cycle, map_prod]
  simp only [RingHom.map_det]

theorem small_cl {η : T.LevelClassGroup →* Rˣ} (h : Near η) (ne : (tames T).Nonempty) : Small T (.ofChar (η.comp T.toCl.toMonoidHom)) := by
  refine ⟨⟨PComplete.mem_maximalIdeal p R, fun _ _ => ?_, fun g m => ?_⟩, fun g _ _ => by simpa [MatRep.ofChar] using h (T.toCl g), ne⟩
  · simp only [MatRep.ofChar_apply]; exact (Det.isCont_char (p := p) η h).comp T.toCl.continuous
  have o : T.toCl g = 1 := let ⟨_, hw, hg⟩ := m; (cl_coe g).symm.trans (cl_eq_one_of_mem_I hw hg)
  ext; simp [MatRep.ofChar, o]

variable {η : T.LevelClassGroup →* Rˣ} (hη : Near η) {c : Conds B F Unit (𝔸 R (wildLev F).H)}
include hη

theorem push_xi (ne : (tames T).Nonempty) {j} (good : Det.Good t j (1 : MatRep F.G Unit R) c) {φ : T.LevelClassGroup →ₜ* G} {Φ} (h : IsTwistedPushforward (fun g => algebraMap R (𝕆 R) (η g)) φ Φ) {ρ}
    (hρ : universalTwist F.ε (φ.comp T.toCl).toMonoidHom (.ofChar (η.comp T.toCl.toMonoidHom)) = ρ) :
    (∀ v, AtEdge (inc R G) (cpt ρ v) ∧ IsPos t ((algebraMap R⟦X⟧ _).comp (PowerSeries.C.comp j)) (inc R G) (cpt ρ v) ((c.map (glob (wildLev F) T)).map Φ v)) ∧ ∃ u, IsUnit u ∧
      Φ (xi (inc R T.LevelClassGroup) (universalTwist F.ε T.toCl.toMonoidHom (1 : MatRep F.G Unit R)) T (c.map (glob (wildLev F) T))) = inc R G u * xi (inc R G) ρ T ((c.map (glob (wildLev F) T)).map Φ) := by
  have s := small_cl hη ne
  have s1 := Det.small_one s
  obtain ⟨Ψ, k⟩ := exists_sh (p := p) hη PowerSeries.C unit_C φ.toMonoidHom
  have := k.loc; have := h.loc
  have er : (universalTwist F.ε T.toCl.toMonoidHom (1 : MatRep F.G Unit R)).map Ψ = ρ := hρ ▸ MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [Det.universalTwist_apply, Det.taut, k.alg, k.grp, MatRep.ofChar]; ring
  refine ⟨fun v => ?_, Det.xi_hom s1.isRep_universalTwist₂ ne (fun v => (good.glob s1 v).1) Ψ (h.comp_inc (p := p) k) er⟩
  have e := Det.edge s (φ.comp T.toCl) v
  rw [hρ] at e; clear hρ; subst er
  have m := (good.glob s1 v).map (Det.ne_two B) (Det.edge s1 T.toCl v) Ψ Φ (h.comp_inc (p := p) k) e
  rw [show Ψ.comp ((algebraMap R _).comp j) = (algebraMap R⟦X⟧ _).comp (PowerSeries.C.comp j) from RingHom.ext fun a => by
    simp [IsScalarTower.algebraMap_apply R R⟦X⟧ (𝕀 R _), k.alg]] at m
  exact ⟨e, m⟩

variable [Fact (7 ≤ p)] {u : B.PrimesAboveP F.K} {𝒯 : Companions₂.Torus u.K} {j : CompletedUnramifiedIntegers p u.K →+* R}

omit hη in
theorem change_xi {x : MatRep F.G Unit R} (s : Small T x) (r : Retr 𝒯 X T) (Ω : 𝕀 R 𝒯.G →+* 𝕀 R 𝒯.G) [IsLocalHom Ω] (al : ∀ a, Ω (algebraMap R⟦X⟧ _ a) = algebraMap R⟦X⟧ _ a)
    {d : Conds B F Unit (𝔸 R 𝒯.G)} (pos : ∀ v, AtEdge (inc R 𝒯.G) (cpt ((r.rep x).map Ω) v) ∧
      IsPos t ((algebraMap R⟦X⟧ _).comp (PowerSeries.C.comp (j.comp (CharacterCase.CharacterBoundary.unr u.K)))) (inc R 𝒯.G) (cpt ((r.rep x).map Ω) v) (d v))
    (cs : ∀ v ≠ u, ∀ i g, ∃ y, d v i g = algebraMap (𝕆 R) _ y) : ∃ a y, IsUnit a ∧ IsUnit y ∧ xi (inc R 𝒯.G) ((r.rep x).map Ω) T d = algebraMap (𝕆 R) _ y * (inc R 𝒯.G a *
      xi ((inc R 𝒯.G).comp Ω) (r.rep x) T (Function.update ((Companions₂.away t j x).map (algebraMap (𝕆 R) _)) u (d u))) := by
  refine change_off (r.isRep s) s.3 Ω (fun v => ⟨(pos v).1, (pos v).2.1⟩) fun v ne => ?_
  have er : (Companions₂.atInf x v).map (algebraMap R⟦X⟧ (𝕀 R 𝒯.G)) = cpt ((r.rep x).map Ω) v := by
    rw [show ∀ ρ : MatRep F.G Unit _, cpt (ρ.map Ω) v = (cpt ρ v).map Ω from fun _ => rfl, r.cpt_away ne]
    generalize Companions₂.atInf x v = y
    exact MonoidHom.ext fun g => Matrix.ext fun i k => (al (y g i k)).symm
  have aw := Companions₂.isPos_away (t := t) (j := j) s v
  have m := aw.2.map (f' := inc R 𝒯.G) (Det.ne_two B) aw.1 (algebraMap R⟦X⟧ (𝕀 R 𝒯.G)) (algebraMap (𝕆 R) _) (RingHom.ext fun _ => by simp [inc])
  rw [er] at m
  exact ⟨(m (pos v).1).1, const_change (Det.ne_two B) aw.1 aw.2 er (pos v).1 (pos v).2 (cs v ne)⟩

set_option maxHeartbeats 400000 in
theorem retr_xi {χ : F.G →* Rˣ} (s : Small T (.ofChar χ)) (good : Det.Good t (j.comp (CharacterCase.CharacterBoundary.unr u.K)) (1 : MatRep F.G Unit R) c) (r : Retr 𝒯 X T) {Φ}
    (h : IsTwistedPushforward (fun g => algebraMap R (𝕆 R) (η g)) r.φ Φ) {δ : 𝒯.G → R} {τ} (k : IsTwistedPushforward (fun g => PowerSeries.C (δ g)) (fun g => g) τ) (eq : ∀ g, (η (T.toCl g)).1 = χ g * δ (r.φ (T.toCl g)))
    {d} (hd : (c.map (glob (wildLev F) T)).map Φ = d) (cs : ∀ v ≠ u, ∀ i g, ∃ y, d v i g = algebraMap (𝕆 R) _ y) : ∃ a y, IsUnit a ∧ IsUnit y ∧
    Φ (xi (inc R T.LevelClassGroup) (universalTwist F.ε T.toCl.toMonoidHom (1 : MatRep F.G Unit R)) T (c.map (glob (wildLev F) T))) = inc R 𝒯.G a * algebraMap (𝕆 R) _ y *
      xi ((inc R 𝒯.G).comp ((An.Two.Aux.tw R 𝒯.d).comp τ)) (r.rep (.ofChar χ)) T (Function.update ((Companions₂.away t j (.ofChar χ)).map (algebraMap (𝕆 R) _)) u (d u)) := by
  have := k.loc
  have : IsLocalHom (An.Two.Aux.tw R 𝒯.d) := .of_surjective _ (An.Two.Aux.tw_bij R 𝒯.d).2
  obtain ⟨pos, a, ha, e⟩ := push_xi hη s.3 good h (ρ := (r.rep (.ofChar χ)).map ((An.Two.Aux.tw R 𝒯.d).comp τ)) (MonoidHom.ext fun g => Matrix.ext fun i l => by
    have rp : r.rep (.ofChar χ) g i l = of _ (r.φ (T.toCl g)) * algebraMap R⟦X⟧ _ (onePow R (unitLog₂ (F.ε g) / 𝒯.d (r.φ (T.toCl g))) * PowerSeries.C (χ g).1) := by
      simp only [Retr.rep, MatRep.twist_apply, MatRep.base, MatRep.map_apply, Matrix.smul_apply, Matrix.map_apply, Units.smul_def, smul_eq_mul, MatRep.ofChar_apply]; rfl
    rw [Det.universalTwist_apply, MatRep.ofChar_apply]
    show of _ (r.φ (T.toCl g)) * algebraMap R⟦X⟧ (𝕀 R 𝒯.G) (onePow R (unitLog₂ (F.ε g))) * algebraMap R⟦X⟧ _ (.C (η (T.toCl g)).1) = An.Two.Aux.tw R 𝒯.d (τ (r.rep (.ofChar χ) g i l))
    rw [← div_mul_cancel (unitLog₂ (F.ε g)) (𝒯.d (r.φ (T.toCl g))), rp]
    simp only [RingHom.map_mul, MonoidHom.map_mul, Units.val_mul, k.alg, k.grp, An.Two.Aux.tw_alg, An.Two.Aux.tw_of, eq]; ring)
  have al (a) : (An.Two.Aux.tw R 𝒯.d).comp τ (algebraMap R⟦X⟧ _ a) = algebraMap R⟦X⟧ _ a := by rw [RingHom.comp_apply, k.alg, An.Two.Aux.tw_alg]
  rw [hd] at pos e
  obtain ⟨w, y, hw, hy, k⟩ := change_xi s r _ al pos cs
  have key {A : Type} [CommRing A] (a w y x : A) : a * (y * (w * x)) = a * w * y * x := by ring
  exact ⟨_, y, ha.mul hw, hy, e.trans (by rw [k, (inc R 𝒯.G).map_mul]; exact key ..)⟩

end ArtinAllFields.EF.MC.ExplicitLocalUnit
