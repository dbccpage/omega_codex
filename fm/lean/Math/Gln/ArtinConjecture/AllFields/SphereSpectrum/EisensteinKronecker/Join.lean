import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.HeisenbergGroup
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.Torus
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
open PerfectRings
open ArtinSoluble.Z.K (cob cob_apply map_cob cob_map cob_mem cob_congr)
variable {p : ℕ} [hp : Fact p.Prime] {E 𝔞 𝔟 k J : Type} [Field E] [CharZero E] [Field k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
  [AddCommGroup 𝔞] [Module E 𝔞] [TopologicalSpace 𝔞] [Tate 𝔞] [ContinuousConstSMul E 𝔞] [One 𝔞]
  [AddCommGroup 𝔟] [Module E 𝔟] [TopologicalSpace 𝔟] [Tate 𝔟] [ContinuousConstSMul E 𝔟] [One 𝔟] [Fintype J] [DecidableEq J]
  (D : Kernel p E 𝔞 𝔟 k) (ω : GL J E →* k) {n : ℕ} {M : Type} [AddCommGroup M] [Module k M]

theorem closed_apply {V M N : Type} [AddCommGroup N] {z : List V → M → N} (h : cob z = 0) (m s) : cob (z · m) s = 0 := by rw [← cob_apply, h]; rfl

variable (E) in
abbrev stdVec (i : J) : Vec E J := ⟨_, std_ne E i⟩

variable (𝔞 𝔟) in
def ambientTwistedRep : Representation k (Sym E 𝔟 k J) (PseudoMeasureFunctions 𝔞 𝔟 k J) := funRep ((affAct 𝔞).comp Sym.aff) (tws (ω.comp Sym.lin) (AlgHom.toEnd.comp Sym.aut))

theorem ambientTwistedRep_apply (g f x) : ambientTwistedRep 𝔞 𝔟 ω g f x = ω g.a.γ • Sym.aut g (f ((affAct 𝔞 g.a).symm x)) := rfl

theorem ambientTwistedRep_eq (g f) : ambientTwistedRep 𝔞 𝔟 ω g f = ω g.a.γ • conj (.id k _) (· + -line 𝔞 g.a.v 1) (glAmbientAction g.a.γ (conj (PseudoMeasure.twist g.ξ g.cont) id f)) :=
  funext fun x => by rw [ambientTwistedRep_apply, affAct_symm, sub_eq_add_neg]; rfl

theorem ambientTwistedRep_twist (ξ c f) : ambientTwistedRep 𝔞 𝔟 ω ⟨1, ξ, c⟩ f = conj (PseudoMeasure.twist ξ c) id f := by ext x; rw [ambientTwistedRep_apply, affAct_symm]; simp [Sym.aut_twist]

theorem ambientTwistedRep_gl (γ f) : ambientTwistedRep 𝔞 𝔟 ω (Sym.ofGeneralLinear γ) f = ω γ • glAmbientAction γ f := funext fun x => by
  rw [ambientTwistedRep_apply, affAct_symm, Sym.aut_gl rfl, show (Sym.ofGeneralLinear γ).a.v = 0 from rfl, line_nil, sub_zero]; rfl

variable (𝔞 𝔟) in
abbrev yAct : TwistedAffineMap (dual (E := E) (J := J)) →* ((J → 𝔞) × (J → 𝔟)) ≃ₜ ((J → 𝔞) × (J → 𝔟)) := prodAct (affAct 𝔞) ((glAct 𝔟).comp TwistedAffineMap.lin)

theorem yAct_symm (a : TwistedAffineMap (dual (E := E) (J := J))) (y) : (yAct 𝔞 𝔟 a).symm y = ((affAct 𝔞 a).symm y.1, mat 𝔟 a.γ⁻¹.val y.2) := rfl

variable (q : Sym E 𝔟 k J →* Sym E 𝔟 k J)

def symRep (O : Set ((J → 𝔞) × (J → 𝔟))) (h : ∀ g, Set.MapsTo (yAct 𝔞 𝔟 (q g).a) O O) : Representation k (Sym E 𝔟 k J) (SchwartzSubmodule₂ k k O) :=
  mulRep ((yAct 𝔞 𝔟).comp (Sym.aff.comp q)) (fun g y => (q g).ξ y.2) (fun g => (IsLocallyConstant.iff_continuous _).2 (q g).cont.snd') (by simp)
    (fun _ _ _ => by rw [map_mul]; rfl) O h

theorem symRep_apply (O h g f y) : (symRep q O h g f).1 y = (q g).ξ ((yAct 𝔞 𝔟 (q g).a).symm y).2 * f.1 ((yAct 𝔞 𝔟 (q g).a).symm y) := rfl

theorem R_mono : Monotone (D.arr J).R := fun _ _ l => biSup_mono l
theorem arrangementFunctions_mono : Monotone (D.arr J).ArrangementSubalgebra := fun _ _ l => sup_le_sup_left (R_mono D l) _

variable (𝔟 k) in
def cpt (O : Set (J → 𝔞)) (S : Set (Vec E J)) : Submodule k (PseudoMeasureFunctions 𝔞 𝔟 k J) := SchwartzSubmodule₂ k _ O ⊓ .pi .univ fun _ => ofCube (Lam 𝔟 k) S

theorem cpt_le (O S) : cpt 𝔟 k O S ≤ ofCube (D.arr J).ArrangementSubalgebra S := fun f ⟨⟨l, c, _⟩, m⟩ => by
  rw [show f = ∑ g ∈ (OrientedSphereDiagram.finite_range l c).toFinset, fun x => (f ⁻¹' {g}).indicator (M := k) 1 x • g by ext; simp [Set.indicator_apply]]
  refine sum_mem fun g h => ?_
  obtain rfl | ne := eq_or_ne g 0
  · simp only [smul_zero]; exact zero_mem _
  obtain ⟨x, rfl⟩ := (Set.Finite.mem_toFinset _).1 h
  have := OrientedSphereDiagram.indicator_mem_schwartz (k := k) (OrientedSphereDiagram.isCompact_fiber l c ne) (l _)
  exact D.smul_mem_arrangementFunctions ⟨this.1.continuous, this.2⟩ (m x trivial)

variable {O : Set (J → 𝔞)} (hO : ∀ g, Set.MapsTo (affAct 𝔞 (q g).a) O O) (ρ : Representation k (Sym E 𝔟 k J) M)

abbrev cEnd : CarrierData k (Sym E 𝔟 k J) (Option (Vec E J)) M (PseudoMeasureFunctions 𝔞 𝔟 k J) :=
  ⟨optAct (vecAct.comp (Sym.lin.comp q)), ρ, (ambientTwistedRep 𝔞 𝔟 ω).comp q, opt ⊥ (cpt 𝔟 k O), Sends.opt .bot .bot fun g _ _ l f m =>
    ⟨(scRep ((affAct 𝔞).comp (Sym.aff.comp q)) ((tws (ω.comp Sym.lin) (AlgHom.toEnd.comp Sym.aut)).comp q) O hO g ⟨f, m.1⟩).2,
      fun _ _ => (Lam 𝔟 k _).smul_mem (lam_mono (image_vec l) (lam_gl (q g).a.γ (lam_twist _ (q g).cont (m.2 _ trivial)))) _⟩⟩

abbrev join : CarrierData k (Sym E 𝔟 k J) (JoinLabel E J) M (PseudoMeasureFunctions 𝔞 𝔟 k J) :=
  ⟨optAct (cEnd ω q hO ρ).act, ρ, (ambientTwistedRep 𝔞 𝔟 ω).comp q, opt (cEnd ω q hO ρ).car (opt (ofCube (D.arr J).R) (ofCube (D.arr J).ArrangementSubalgebra)), by
    have h : Sends (vecAct.comp (Sym.lin.comp q)) ((ambientTwistedRep 𝔞 𝔟 ω).comp q) (ofCube (D.arr J).ArrangementSubalgebra) (ofCube (D.arr J).ArrangementSubalgebra) := fun g _ _ l f m => by
      rw [MonoidHom.comp_apply, ambientTwistedRep_eq]
      exact Submodule.smul_mem _ _ (D.conj_translate_mem_Oh _ (arrangementFunctions_mono D (image_vec l) (D.glAmbientAction_mem_Oh _ (D.conj_twist_mem_Oh _ _ m))))
    refine Sends.opt (cEnd ω q hO ρ).map_mem (Sends.opt .bot .bot (h.of_le (cpt_le D O))) (Sends.opt (fun g _ _ l f m => ?_) (h.of_le fun _ _ => Algebra.mem_sup_right) h)
    rw [MonoidHom.comp_apply, ambientTwistedRep_eq]
    exact Submodule.smul_mem _ _ (D.R_move _ (R_mono D (image_vec l) (D.R_gl _ (D.R_twist _ _ m))))⟩

theorem join_excision [Module (ZMod p) M] : (join D ω q hO ρ).IsCarriedQuasiIso (cEnd ω q hO ρ) some (.id M) ∧ ∀ y, (cEnd ω q hO ρ).Tot ⊤ y → cob y = 0 →
    ∃ z, (join D ω q hO ρ).Tot ⊤ z ∧ cob z = 0 ∧ pull id some (AddMonoidHom.id M) (.id _) z = y :=
  CarrierData.Hom.quasiIso_restriction_of_injective p (A := ⊥) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => by simp⟩ (Option.some_injective _) injective_id (by simp)
    fun _ => by
      rw [AddMonoidHom.range_eq_top.2 surjective_id]
      refine CarrierData.ex_of_cech p rfl (.cone (.of_exactAt fun r => ?_) fun _ _ l => arrangementFunctions_mono D (Set.image_mono l))
      rw [← cech_eq, ← cech_eq]; exact (D.valid J).excision (·.2.2) (span_vec _) r

def vs (S : Set (JoinLabel E J)) : Set (J → E) := Subtype.val '' (some ⁻¹' (some ⁻¹' S))

theorem mem_join {S f} : f ∈ (join D ω q hO ρ).car S ↔ f ∈ (D.arr J).ArrangementSubalgebra (vs S) ∧ (some none ∉ S → f ∈ (D.arr J).R (vs S)) ∧
    (none ∉ S → f ∈ cpt 𝔟 k O (some ⁻¹' (some ⁻¹' S))) ∧ (none ∉ S → some none ∉ S → f = 0) := by
  by_cases a : none ∈ S <;> by_cases b : some none ∈ S <;> simp [opt, a, b, ofCube, vs]
  exacts [Algebra.mem_sup_right, fun h => cpt_le D O _ h, ⟨by simp +contextual, (·.2.2.2)⟩]

abbrev whole := join D ω (.id _) (O := .univ) (fun _ _ => id) (symRep (𝔞 := 𝔞) (.id _) .univ fun _ _ => id)

structure IsSq (z : List (Heis E 𝔟 k J × Option (Vec E J)) → SchwartzSubmodule₂ k k (.univ : Set (J → 𝔟)) → PseudoMeasure (J → 𝔟) k)
    (Z : List (Sym E 𝔟 k J × JoinLabel E J) → SchwartzSubmodule₂ k k (.univ : Set ((J → 𝔞) × (J → 𝔟))) → PseudoMeasureFunctions 𝔞 𝔟 k J) : Prop where
  tot : (whole D ω).Tot ⊤ Z
  closed : cob Z = 0
  valueEq : ∀ s f x, Z (List.map (Prod.map id some) s) f x = z (s.map (Prod.map Heis.ofSym id)) (toSc fun l => f.1 (x, l))
  supp : ∀ s (f : SchwartzSubmodule₂ k k (.univ : Set ((J → 𝔞) × (J → 𝔟)))), some none ∉ lab s → (∀ y, f.1 y ≠ 0 → y.2 ∈ off 𝔟 k (vecs s)) → Z s f = 0

theorem off_anti : Antitone (off 𝔟 k : Set (J → E) → _) := fun _ _ l _ ⟨ξ, c, z, n⟩ => ⟨ξ, c, fun v m => z v (l m), n⟩

theorem off_gl (γ : GL J E) {S l} : l ∈ off 𝔟 k S → mat 𝔟 γ.val l ∈ off 𝔟 k (γ.val.mulVec '' S) := fun ⟨ξ, c, z, n⟩ =>
  ⟨ξ.compAddMonoidHom (mat 𝔟 γ⁻¹.val), c.comp (mat 𝔟 γ⁻¹.val).continuous, by simpa [mat_line] using z, by simpa [mat_mat] using n⟩

variable (p) in
theorem ex_tame [Algebra (ZMod p) k] {W N : Type} [AddCommGroup N] [Module k N] [Module (ZMod p) N] {Ω : Set ((J → 𝔞) × (J → 𝔟))} {h}
    {X : CarrierData k (Sym E 𝔟 k J) W (SchwartzSubmodule₂ k k Ω) N} (hq : ∀ ξ c, q ⟨1, ξ, c⟩ = ⟨1, ξ, c⟩) (hρ : X.ρ = symRep q Ω h) (act : ∀ g : Sym E 𝔟 k J, g.a = 1 → X.act g = 1)
    {T : Set W → Set _} (st : X.Stab ⊤ fun S => within k Ω (T S))
    (fix : ∀ S, ∀ y ∈ T S, ∃ ξ c, (∀ x ∈ X.car S, X.σ ⟨1, ξ, c⟩ x = x) ∧ ξ y.2 ≠ 1) : X.IsRelativelyExact ⊤ ⊥ fun S => within k Ω (T S) := by
  refine CarrierData.Central.ex_char p (A := Sym.aff.ker) ⟨fun g (a : g.a = 1) h (b : h.a = 1) => Sym.ext (by simp [a, b]) (by ext; simp [a, b, mul_comm]), act⟩ st fun S y m => ?_
  obtain ⟨ξ, c, fix, ne⟩ := fix S y m
  obtain ⟨n, n0, e⟩ := absorb_one y.2 (((IsLocallyConstant.iff_continuous _).2 c).eventually_eq 0)
  exact ⟨⟨1, ξ, c⟩, rfl, fix, (ξ ·.2), (IsLocallyConstant.iff_continuous _).2 c.snd',
    isOfFinOrder_iff_pow_eq_one.2 ⟨n, by omega, by simpa only [ξ.map_nsmul_eq_pow, ξ.map_zero_eq_one] using e⟩, ne,
    fun f y => by rw [hρ, symRep_apply, hq, map_one]; rfl⟩

variable {D ω} {z : List (Heis E 𝔟 k J × Option (Vec E J)) → SchwartzSubmodule₂ k k (.univ : Set (J → 𝔟)) → PseudoMeasure (J → 𝔟) k}

theorem exists_isSq [Algebra (ZMod p) k] {y} (t : (cEnd ω (.id _) (O := .univ) (fun _ _ => id) (whole D ω).ρ).Tot ⊤ y) (cl : cob y = 0)
    (e : ∀ s f x, y s f x = z (s.map (Prod.map Heis.ofSym id)) (toSc fun l => f.1 (x, l))) : ∃ Z, IsSq D ω z Z := by
  obtain ⟨Z, tZ, cZ, rfl⟩ := (join_excision D ω _ _ _).2 y t cl
  have inv (g S) : some none ∈ (whole D ω).act g '' S ↔ some none ∈ S := ((whole D ω).act g).injective.mem_set_image (a := some none)
  obtain ⟨b, tb, -, eb⟩ := ex_tame p (.id _) (X := whole D ω) (T := fun S => {y | some none ∉ S ∧ y.2 ∈ off 𝔟 k (vs S)}) (fun _ _ => rfl) rfl
    (fun g h => (congrArg (optAct (optAct (vecAct.comp TwistedAffineMap.lin))) h).trans (map_one _))
    ⟨fun S T l => within_mono fun y h => ⟨mt (@l _) h.1, off_anti (Set.image_mono (Set.preimage_mono (Set.preimage_mono l))) h.2⟩, fun g _ S f m y n => by
      obtain ⟨y, rfl⟩ := (yAct 𝔞 𝔟 g.a).surjective y
      refine mul_eq_zero_of_right _ ((congrArg f.1 ((yAct 𝔞 𝔟 g.a).symm_apply_apply y)).trans (m y fun h => n ⟨mt (inv g S).1 h.1, off_anti ?_ (off_gl g.a.γ h.2)⟩))
      rintro _ ⟨v, ⟨_ | _ | w, m, ⟨⟩⟩, rfl⟩
      exact ⟨w, ⟨w, m, rfl⟩, rfl⟩⟩
    (fun S y ⟨n, ξ, c, z, ne⟩ => ⟨ξ, c, fun f m => (ambientTwistedRep_twist ω ξ c f).trans (D.twist_fix ξ c (fun v m _ => z v m _) (((mem_join ..).1 m).2.1 n)), ne⟩)
    Z tZ tZ.ann_bot (cZ ▸ zero_mem _)
  have tb' : (whole D ω).Tot ⊤ fun s f => if some none ∈ lab s then 0 else b s f := by
    refine ⟨by simp [tb.nil], fun s _ _ => ?_, fun s f => ?_, fun g _ s f => ?_⟩
    · split_ifs; exacts [(add_zero _).symm, tb.add ..]
    · split_ifs; exacts [zero_mem _, tb.mem s f]
    · rw [CarrierData.labels_map_mv_eq_image, inv]; split_ifs; exacts [(map_zero _).symm, tb.inv ..]
  refine ⟨_, tZ.sub tb'.d, by rw [cob_sub', cob_cob', cZ, sub_self], fun s f x => .trans (congrFun ?_ x) (e s f x), fun s f n h => .trans ?_ (eb s f fun y k => by_contra fun z => k ⟨n, h y z⟩)⟩
  · refine sub_eq_self.2 ((cob_apply ..).trans (cob_mem (S := (⊥ : AddSubgroup _)) fun t l _ => ite_eq_left_iff.2 (((mem_join ..).1 (tb.mem t f)).2.2.2 fun h => ?_)))
    simpa [labels_map_prodMap] using labels_mono l h
  · simp only [Pi.sub_apply, cob_apply _ s f]
    exact congrArg _ (cob_congr fun t l _ => if_neg (mt (labels_mono l ·) n))

theorem notMem_labels_of_forall_ne {G W : Type} {s : List (G × W)} {w} (h : ∀ x ∈ s, x.2 ≠ w) : w ∉ lab s := fun ⟨x, m, e⟩ => h x m e

variable {Z : List (Sym E 𝔟 k J × JoinLabel E J) → SchwartzSubmodule₂ k k (.univ : Set ((J → 𝔞) × (J → 𝔟))) → PseudoMeasureFunctions 𝔞 𝔟 k J} (h : IsSq D ω z Z) (e : Fin n ≃ J)

variable (z) in
abbrev residue (φ : (J → 𝔟) → k) := z ((1, none) :: .ofFn fun i => (1, some (stdVec E (e i)))) (toSc φ)

include h

theorem IsSq.top (f x) : Z (topList e (some none)) f x = residue z e fun l => f.1 (x, l) := by
  have := h.valueEq ((1, none) :: .ofFn fun i => (1, some (stdVec E (e i)))) f x
  simp only [List.map_cons, List.map_ofFn] at this; exact this

theorem IsSq.isJoin (r : IsRes E (residue z e)) : IsJoin D ω e fun s φ => homog (-n) Z (s.map (Prod.map Sym.ofGeneralLinear id)) (toSc φ) := by
  have t := h.tot.homog (-n)
  have lb (s : List (GL J E × JoinLabel E J)) : lab (s.map (Prod.map (Sym.ofGeneralLinear (𝔟 := 𝔟) (k := k)) id)) = lab s := by simp [labels_map_prodMap]
  have mem (s f) := (mem_join ..).1 ((whole D ω).mono (lb s).le (t.mem _ f))
  have top (w f) : homog (-n) Z ((topList e w).map (Prod.map Sym.ofGeneralLinear id)) f = Z (topList e w) f :=
    (if_pos (by simp [topList])).trans (by rw [topList, List.map_cons, List.map_ofFn]; rfl)
  refine ⟨fun s φ l => if_neg (by rw [List.length_map]; omega), fun s φ ψ a b => ?_, fun s φ _ => (cob_map _ (homog (-n) Z · _) s).symm.trans (closed_apply (homog_closed _ h.closed) _ _),
    fun γ s φ a => ?_, fun s _ _ => (mem s _).1, fun s _ _ a b => (mem s _).2.2.2 (notMem_labels_of_forall_ne a) (notMem_labels_of_forall_ne b), fun s φ a b x c => ?_,
    ⟨_, r, fun φ a x => by rw [top, h.top, toSc_val a]⟩, fun s _ _ a => (mem s _).2.1 (notMem_labels_of_forall_ne a),
    fun s φ a b c => ite_eq_right_iff.2 fun _ => h.supp _ _ (lb s ▸ notMem_labels_of_forall_ne b) ?_, fun ξ c φ a b => ?_⟩
  · rw [← t.add]; exact congrArg _ (toSc_eq _ (by simp [toSc_val, a, b]))
  · rw [← ambientTwistedRep_gl]
    refine .trans (congrArg₂ _ ?_ (toSc_eq _ fun y => ?_)) (t.inv (Sym.ofGeneralLinear γ) _ _)
    · simp only [List.map_map]; exact List.map_congr_left fun x _ => Prod.ext (map_mul Sym.ofGeneralLinear _ _) rfl
    · rw [symRep_apply, toSc_val a, yAct_symm, affAct_symm, MonoidHom.id_apply, show (Sym.ofGeneralLinear γ).a.v = 0 from rfl, line_nil, sub_zero]; exact (one_mul _).symm
  · obtain ⟨u, eu⟩ := exists_list (π := some) ((lb s).le.trans (labels_subset_iff.2 fun x m => Option.ne_none_iff_exists.1 (b x m)))
    rw [← eu, homog]; split_ifs
    · rw [h.valueEq, toSc_val a]; simp only [c]; exact (h.valueEq u 0 x).symm.trans (congrFun (h.tot.map_zero _) x)
    · rfl
  · rw [toSc_val a, show vecs _ = vecs s from congrArg vs (lb s)]; exact c
  · have eq (y : _) : ξ y.2 * φ y = ((whole D ω).ρ ⟨1, ξ, c⟩ (toSc φ)).1 y := by rw [symRep_apply, toSc_val a, MonoidHom.id_apply, map_one]; rfl
    rw [top, top, ← ambientTwistedRep_twist ω, toSc_eq _ eq]
    refine .trans (sub_eq_zero.1 ?_) (h.tot.inv ⟨1, ξ, c⟩ _ _)
    rw [topList, List.map_cons, List.map_ofFn]
    refine top_sub (closed_apply h.closed _) ⊥ _ _ _ _ (fun s k => ?_) fun i s k => h.supp s _ (fun ⟨x, m, e⟩ => ?_)
      fun y n => off_anti ?_ (b (e i) y (right_ne_zero_of_mul ((eq y).trans_ne n)))
    · apply ((mem_join ..).1 (h.tot.mem s _)).2.2.2 <;> rintro ⟨x, m, e⟩ <;> obtain ⟨j, rfl | rfl⟩ := k x m <;> cases e
    · obtain (rfl | rfl) | ⟨j, ne, rfl | rfl⟩ := k x m <;> cases e
    · rintro _ ⟨v, ⟨x, m, eq⟩, rfl⟩
      obtain (rfl | rfl) | ⟨j, ne, rfl | rfl⟩ := k x m <;> cases eq
      exacts [⟨e j, e.injective.ne ne, (Matrix.one_mulVec _).symm⟩, ⟨e j, e.injective.ne ne, rfl⟩]

theorem IsSq.exists_torus (r : IsRes E (residue z e)) : ∃ (t : Fin n → J → E) (f : _), (∀ i, (whole D ω).ρ (Sym.ofAff ⟨t i, 1⟩) f = f) ∧
    Kron.kuhn (fun s => massPs (Z s f 0)) (fun T => (Sym.ofAff ⟨∑ i ∈ T, t i, 1⟩, none)) ≠ 0 := by
  obtain ⟨φ, ψ, c, a, b, c0, per, H⟩ := D.alpha_ne r
  have ef := toSc_val (a.prod b)
  set f := toSc fun y : _ × _ => φ y.1 * ψ y.2
  let T (v : J → E) : Sym E 𝔟 k J := Sym.ofAff ⟨v, 1⟩
  have Ta (v w) : T (v + w) = T v * T w := (congrArg Sym.ofAff (by ext1 <;> simp)).trans (map_mul ..)
  have fix (i : _) : (whole D ω).ρ (T (-std E i)) f = f := by ext y; simp [symRep_apply, yAct_symm, affAct_symm, T, ef, line_minus, per i _]
  have σT (v F) : (whole D ω).σ (T v) F = conj (.id k _) (· + -line 𝔞 v 1) F := by
    ext x; simp [ambientTwistedRep_apply, affAct_symm, show Sym.aut (T v) = 1 from map_one Sym.aut, sub_eq_add_neg, T]
  have mem (s : _) := (mem_join ..).1 (h.tot.mem s f)
  refine ⟨fun i => -std E (e i), f, fun i => fix _, fun ku => c0 ?_⟩
  let u : (J → E) × Option (Fin n) → _ × JoinLabel E J := Prod.map T (Option.map fun i => some (stdVec E (e i)))
  have nc (s : _) : some none ∉ lab (List.map u s) := by simp [u, labels_map_prodMap]
  have := iteratedDifference_top_eq_zero (z := fun s => massPs (Z (s.map u) f 0)) (fun i => -std E (e i))
    (fun s => by rw [← map_cob, ← cob_apply (fun s => Z (s.map u) f), ← cob_map u (Z · f), closed_apply h.closed]; exact map_zero _)
    (fun s k => by rw [(mem _).2.2.2 (by simpa [u, labels_map_prodMap] using notMem_labels_of_forall_ne k) (nc s)]; exact map_zero _)
    (fun i s k => congrArg massPs <| congrFun (a := 0) (by
      rw [← D.move_fix (-line 𝔞 (-std E (e i)) 1) ?_ ((mem _).2.1 (nc s)), ← σT, ← h.tot.inv, fix]
      · simp only [List.map_map]
        exact congrArg (Z · f) (List.map_congr_left fun x _ => Prod.ext (Ta _ _) (congrArg (· (u x).2) (map_one (whole D ω).act)).symm)
      · rintro _ ⟨v, ⟨_, m, eq⟩, rfl⟩
        obtain ⟨⟨x, _ | j⟩, m', rfl⟩ := List.mem_map.1 m <;> cases eq
        simp [line_minus, show j ≠ i by simpa using k _ m'])) ((Kron.kuhn_map _ u fun s => massPs (Z s f 0)).trans ku)
  have low : Z (topList e none) f - Z (topList e (some none)) f ∈ lower (D.arr J).ArrangementSubalgebra (std E) := by
    refine top_sub (closed_apply h.closed _) (lower (D.arr J).ArrangementSubalgebra (std E)).toAddSubgroup _ _ _ _ (fun s k => ?_) fun i s k => Submodule.mem_iSup_of_mem (e i) (arrangementFunctions_mono D ?_ (mem s).1)
    · apply (mem s).2.2.2 <;> rintro ⟨x, m, e⟩ <;> obtain ⟨j, rfl | rfl⟩ := k x m <;> cases e
    · rintro _ ⟨v, ⟨x, m, eq⟩, rfl⟩
      obtain (rfl | rfl) | ⟨j, ne, rfl | rfl⟩ := k x m <;> cases eq <;> exact ⟨e j, e.injective.ne ne, rfl⟩
  have low' : Z (topList e (some none)) f - (φ · • residue z e ψ) ∈ lower (D.arr J).ArrangementSubalgebra (std E) := by
    have l := (IsLocallyConstant.iff_continuous _).2 a.1
    rw [show Z _ f - _ = ∑ g ∈ (OrientedSphereDiagram.finite_range l a.2).toFinset, fun x => (φ ⁻¹' {g}).indicator (M := k) 1 x • (residue z e (g • ψ) - g • residue z e ψ) by
      ext; simp [Set.indicator_apply, h.top, ef, Pi.smul_def]]
    refine sum_mem fun g _ => ?_
    have r0 : residue z e 0 = 0 := (h.top e 0 0).symm.trans (congrFun (h.tot.map_zero _) 0)
    obtain rfl | ne := eq_or_ne g 0
    · simp only [zero_smul, r0, sub_self, smul_zero]; exact zero_mem _
    have s := OrientedSphereDiagram.indicator_mem_schwartz (k := k) (OrientedSphereDiagram.isCompact_fiber l a.2 ne) (l _)
    exact (iSup_le fun i y m => Submodule.mem_iSup_of_mem i (D.smul_mem_arrangementFunctions ⟨s.1.continuous, s.2⟩ m) : lower (Lam 𝔟 k) (std E) ≤
      (lower (D.arr J).ArrangementSubalgebra (std E)).comap (.pi fun x => (φ ⁻¹' {g}).indicator (M := k) 1 x • .id)) (by have := r.lin g ψ 0 b .zero; rwa [r0, add_zero, add_zero] at this)
  rw [← this, ← massPs_alg (𝔟 := 𝔟) (J := J) c, ← H (Z (topList e none) f) (R_mono D ?_ ((mem _).2.1 (by simp [topList, lab]))) (by simpa using add_mem low low') 0,
    List.ofFn_comp' e (-std E ·), iteratedDifference_eq_sum_powerset _ (List.nodup_ofFn.2 e.injective), map_sum, Finset.eq_univ_of_forall (s := (List.ofFn e).toFinset) (by simpa using fun j => e.surjective j)]
  · refine Finset.sum_congr Finset.powerset_univ.symm fun S _ => ?_
    have fx : (whole D ω).ρ (T (∑ i ∈ S, -std E i)) f = f := Finset.sum_induction _ (fun v => (whole D ω).ρ (T v) f = f)
      (fun _ _ a b => by rw [Ta, map_mul, Module.End.mul_apply, b, a]) (congrArg (· f) (map_one (whole D ω).ρ)) fun i _ => fix i
    have := h.tot.inv (T (∑ i ∈ S, -std E i)) (topList e none) f
    rw [fx, σT, CarrierData.mv, show (whole D ω).act (T (∑ i ∈ S, -std E i)) = 1 from map_one (whole D ω).act] at this
    rw [map_zsmul]
    refine congrArg (_ • massPs ·) (.trans (congrArg (Z _ f) ?_) ((congrFun this 0).symm.trans ?_))
    · ext j; simp [line_apply, std]
    · simp only [topList, List.map_cons, List.map_ofFn, comp_def, Prod.map_apply, mul_one]; rfl
  · rintro _ ⟨v, ⟨x, m, eq⟩, rfl⟩
    obtain rfl | ⟨i, rfl⟩ := (List.mem_cons.1 m).imp_right List.mem_ofFn.1 <;> cases eq
    exact ⟨_, rfl⟩

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
