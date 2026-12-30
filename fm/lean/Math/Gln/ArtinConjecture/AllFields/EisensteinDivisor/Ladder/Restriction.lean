import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.RestrictionAgreement
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Tower
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F₁ F₂ : Fld E} {n k : ℕ} {R : Type} [CommRing R] [IsLocalRing R]
  [IsArtinianRing R] {A : Set (Place p)} {S : F.Lev} {P : GPt F n R}

theorem exists_kernel {b} (h : IsLocPt b S P) : ∃ G₀, IsGalPExt p F.G G₀ ∧ UnramOutside F.G G₀ S.set ∧
    ∀ g : F.G, ↑g ∈ G₀ ↔ (P.x g).y = 1 := by
  have G := Gal.Univ.galPExt (isNilPt_iff.2 h)
  have le := Subgroup.map_mono (f := F.G.subtype) (K := (Gal.Univ.hom (isNilPt_iff.2 h).1.1).ker) (K' := (GaloisRestriction₂.rep h rfl).ker) fun g (e : P.x g = 1) => congrArg El.y e
  refine ⟨_, ⟨Subgroup.isOpen_mono le G.isOpen, Subgroup.map_subtype_le _, ?_, G.pow_mem.imp fun _ a g m => le (a g m)⟩,
    fun w hw g m => ⟨⟨g, m.2⟩, congrArg El.y (h.unr ⟨g, m.2⟩ ⟨w, hw, m.1⟩), rfl⟩, fun g => Subgroup.mem_map_iff_mem (K := (GaloisRestriction₂.rep h rfl).ker) (x := g) F.G.subtype_injective⟩
  rintro a ha _ ⟨g, m, rfl⟩
  exact ⟨_, (MonoidHom.normal_ker _).conj_mem g m ⟨a, ha⟩, rfl⟩

theorem y_of_pKer {R : Type} [CommRing R] [CA.IsCNL R] {b} {P : GPt F n R} (h : IsLocPt b S P) {g : F.G}
    (hg : ↑g ∈ pKer S) : (P.x g).y = 1 := by
  ext i l
  refine sub_eq_zero.1 ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top).le (Ideal.mem_iInf.2 fun j => Ideal.pow_le_pow_right j.le_succ ?_))
  have ne := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.pow_le_self j.succ_ne_zero)
  generalize hJ : maximalIdeal R ^ j.succ = J at ne
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have su := Ideal.Quotient.mk_surjective (I := J)
  have := IsLocalRing.of_surjective' _ su
  have := IsLocalHom.of_surjective _ su
  have : IsArtinianRing (R ⧸ J) := (isArtinianRing_iff_isNilpotent_maximalIdeal _).2
    ⟨j.succ, by rw [← map_maximalIdeal_of_surjective _ su, ← Ideal.map_pow, hJ]; exact J.map_quotient_self⟩
  obtain ⟨G, a, u, e⟩ := exists_kernel (h.map (Ideal.Quotient.mk J))
  exact Ideal.Quotient.eq.1 (congrFun₂ (((e g).1 (Subgroup.mem_sInf.1 hg G ⟨a, u⟩)).trans (Ideal.Quotient.mk J).mapMatrix.map_one.symm) i l)

theorem Over.refl (h : IsLocPt (.std F A) S P) : Over A S P P := ⟨le_rfl, h, rfl, fun _ => rfl, fun w j d => by
  rw [ramDeg, Subgroup.relIndex_eq_one.2 inf_le_right] at d
  simp [show j = 0 by simpa [(Fact.out : p.Prime).ne_one] using d]⟩

theorem Over.step (hA : IsStable F.G A) (hk : maximalIdeal R ^ k = ⊥) {P₁ : GPt F₁ n R} (h : Over A S P P₁) {ψ}
    (s : F₁.IsStep F₂ ψ) (hp : Purged S k F₁ F₂) : ∃ P₂ : GPt F₂ n R, ResStep A ψ P₁ P₂ ∧ Over A S P P₂ := by
  have : CA.IsCNL R := {}
  have hr : Restricts F₂ (.std F₁ A) P₁ := fun w _ => or_iff_not_imp_left.2 fun ne => by
    obtain ⟨d, m⟩ := not_imp_comm.1 (h.pt.η_zero _) ne
    rw [Gal.Frame.deg_std, one_mul]
    exact GaloisRestriction₂.resDeg_eq s fun u => (hp _ m d.not_wild u).resolve_right fun e => ne (GaloisRestriction₂.η_eq_zero ((h.η _ k e).trans hk.le))
  obtain ⟨P₂, r, pt⟩ := h.pt.exists_res (S' := S.above (s.le.trans h.le)) s.le (fun g m => hA g (h.le m)) (fun _ => id) hr
  refine ⟨P₂, ⟨s, hr, r⟩, s.le.trans h.le, pt, r.t.trans h.t, fun g => (r.x g).trans (h.x _), fun w j dv => ?_⟩
  by_cases d : Deep w; swap
  · simp [GPt.ηIdeal, pt.η_zero w (d ·.1)]
  rw [FieldTowers₂.ramDeg_mul h.le s.le, ← GaloisRestriction₂.ramDeg_place h.le] at dv
  by_cases u : w.place.Unram F₁.G F₂.G
  · rw [show ramDeg w.place F₁ F₂ = 1 from Subgroup.relIndex_eq_one.2 u, mul_one] at dv
    exact (Ideal.span_le.2 (Set.range_subset_iff.2 (r.η w d).1)).trans (h.η _ j dv)
  rcases j with _ | j
  · simp
  rw [FieldTowers₂.ramDeg_step s u] at dv
  rw [pow_succ']
  exact (r.ramified h.pt hr d u).trans (Ideal.mul_mono_right (h.η _ j (Nat.dvd_of_mul_dvd_mul_right (Fact.out : p.Prime).pos dv)))

theorem GaloisRestriction₂.exists_resTo (hA : IsStable F.G A) (hk : maximalIdeal R ^ k = ⊥) (h : IsLocPt (.std F A) S P) (c : R →+* R) [IsLocalHom c] (L : Layer S k F₁) :
    ∃ P₁, ResTo A S P F₁ P₁ ∧ Over A S P P₁ ∧ ∀ w, GaloisRestriction₂.Agree P (P.map c) w → GaloisRestriction₂.Agree P₁ (P₁.map c) w := by
  have : CA.IsCNL R := {}
  induction L with
  | refl => exact ⟨P, .refl, .refl h, fun _ => id⟩
  | step _ s hp ih =>
    obtain ⟨P₁, t, o, a⟩ := ih
    obtain ⟨P₂, r, o'⟩ := o.step hA hk s hp
    exact ⟨P₂, t.step r o', o', fun w H => (a w H).res o.pt (o.pt.map c) r.restricts r.res (r.res.map c) o'.pt (o'.pt.map c)⟩

theorem exists_still (hA : IsStable F.G A) (hS : S.IsDeep) [IsLocalRing (DualNumber R)] {Q : GPt F n (DualNumber R)}
    (h : IsLocPt (.std F A) S Q) {V : Option (Place p)} (hV : IsMarked (Q.map fst) (Q.map snd) V) (B : F.Lev) :
    ∃ F' Q', ResTo A S Q F' Q' ∧ Still (Q'.map fst) (Q'.map snd) ∧ Sees S (Q.map snd) V F' ∧
      ∀ w ∈ B, w ∉ S → w.Unram F.G F'.G := by
  have : Module.Finite R (DualNumber R) := inferInstanceAs (Module.Finite R (R × R))
  have art : IsArtinianRing (DualNumber R) := .of_finite R _
  have : CA.IsCNL (DualNumber R) := {}
  obtain ⟨k, hk⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal _).1 art
  obtain ⟨c, _, hc⟩ : ∃ c : DualNumber R →+* DualNumber R, IsLocalHom c ∧ ∀ x, c x = x ↔ snd x = 0 :=
    ⟨(inlHom R R).comp (fstHom R R R).toRingHom, ⟨fun x u => isUnit_iff_isUnit_fst.2 (isUnit_inl_iff.1 u)⟩,
      fun x => ⟨fun e => congrArg snd e.symm, fun e => TrivSqZeroExt.ext rfl e.symm⟩⟩
  have cv {m} (v : Fin m → DualNumber R) : c ∘ v = v ↔ snd ∘ v = 0 := by simp [funext_iff, hc]
  have cm (y : Mat n (DualNumber R)) : y.map c = y ↔ y.map snd = 0 := by simp [← Matrix.ext_iff, hc]
  have c1 {y : Mat n (DualNumber R)} (e : y = 1) : y.map c = y := e ▸ c.mapMatrix.map_one
  have h' := h.map c
  obtain ⟨G₀, gal, unr, ker⟩ := exists_kernel h
  obtain ⟨H, le, hH⟩ : ∃ H ≤ F.G, ∀ g : F.G, ↑g ∈ H ↔ (Q.x g).y.map c = (Q.x g).y :=
    let K := (GaloisRestriction₂.rep h' ((cv Q.t).2 hV.t)).eqLocus (GaloisRestriction₂.rep h rfl)
    ⟨_, Subgroup.map_subtype_le K, fun g => Subgroup.mem_map_iff_mem (K := K) (x := g) F.G.subtype_injective⟩
  have thin : IsThin S G₀ .univ := ⟨gal, unr, fun w hw => by
    obtain ⟨v, a, rfl⟩ := FieldTowers₂.exists_place F w
    obtain ⟨g, m, ne, e1, e2⟩ := hV.thin v (by simpa [Wild] using hw)
    exact ⟨a * g * a⁻¹, Place.conj_mem_D_smul.2 m, by rwa [GaloisRestriction₂.σ_conj], gal.conj_mem a a.2 g ((ker g).2 (Matrix.ext fun i l => TrivSqZeroExt.ext
      (congrFun₂ (e1.trans (fstHom R R R).toRingHom.mapMatrix.map_one.symm) i l) (congrFun₂ (e2.trans ((cm 1).1 (c1 rfl)).symm) i l))), trivial⟩⟩
  have ag (v) (m : v ∈ V) : GaloisRestriction₂.Agree Q (Q.map c) v := by
    refine ⟨(cv _).2 hV.t, fun g d => (cm _).2 ((hV.marked v m).2 g d), (cv _).2 (hV.marked v m).1, fun hw => ?_⟩
    obtain ⟨e, z⟩ := hV.flag v m hw
    rw [e] at hw ⊢
    exact ⟨_, GaloisRestriction₂.flag_self h hw, by rw [← (cm (Q.k _)).2 z]; exact GaloisRestriction₂.flag_self h' hw⟩
  obtain ⟨F', L, sub, lift, split, un, eff⟩ := exists_layer hS thin (H := H) (fun g m => (hH ⟨g, gal.le m⟩).2 (c1 ((ker _).1 m))) le (V := {v | v ∈ V})
    (fun _ a _ b => Option.mem_unique a b) (fun v m g d => (hH ⟨g, d.2⟩).2 ((ag v m).y _ d.1)) B k
  obtain ⟨Q', r, o, keep⟩ := GaloisRestriction₂.exists_resTo hA hk h c L
  have y (g) : (Q'.x g).y.map c = (Q'.x g).y := by rw [o.x]; exact (hH _).1 (sub g.2)
  have alt (w) (m : w ∈ S) : GaloisRestriction₂.Agree Q' (Q'.map c) w ∨ EffacesAtPlace F G₀ k F' w := (eff w m).imp_left fun ⟨v, m, g, hg, e⟩ =>
    e ▸ keep _ ((ag v m).smul h h' ((hH ⟨g, le hg⟩).1 hg))
  refine ⟨F', Q', r, ⟨(congrArg (snd ∘ ·) o.t).trans hV.t, fun g => (cm _).1 (y g), funext fun w => ?_, fun w => ?_⟩,
    ⟨fun g e => lift g ((hH g).2 ((cm _).2 e)), split⟩, un⟩
  · by_cases z : Q'.η w = 0
    · exact congrArg (snd ∘ ·) z
    obtain ⟨d, m⟩ := not_imp_comm.1 (o.pt.η_zero _) z
    have := ((alt _ m).resolve_right fun e => z (GaloisRestriction₂.η_eq_zero ((o.η w k (e.2 d.not_wild)).trans hk.le))).η
    rw [F'.prime_place] at this
    exact (cv _).1 this
  by_cases hw : Wild w; swap
  · exact .inl ((cm _).1 (c1 (o.pt.k_tame w hw)))
  exact (alt _ (S.isLevel.2 hw)).imp (fun a => (cm _).1 (a.flag_eq o.pt (o.pt.map c) hw (g := 1) (one_smul _ _) (y 1) (GaloisRestriction₂.flag_self o.pt hw) (GaloisRestriction₂.flag_self (o.pt.map c) hw)))
    fun e g m => by rw [GPt.map_x, El.map_y, o.x, (ker (Fld.res o.le g)).1 (e.1 hw ⟨m, g.2⟩)]; exact Matrix.map_one _ rfl rfl

end ArtinAllFields.EisensteinLadder
