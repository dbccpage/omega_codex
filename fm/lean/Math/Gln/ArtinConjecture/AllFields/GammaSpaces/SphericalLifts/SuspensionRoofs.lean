import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.SuspensionChains
open CategoryTheory Limits AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum

namespace SphericalLifts
variable {p : ℕ} {I J : Type} [SmallCategory I] [SmallCategory J] {X Y Z : Cx p I} {a : GammaLift X} {b : GammaLift Y} {c : GammaLift Z} {e e' : ℤ}

def it (X : Cx p I) : ℕ → Cx p I
  | 0 => X
  | n + 1 => sh (it X n)

def up (X : Cx p I) : ∀ n i, X.M i ≃+ (it X n).M i
  | 0 => fun _ => .refl _
  | n + 1 => up X n

theorem isMap_iteratedShift_up (X : Cx p I) : ∀ n : ℕ, IsMap (𝟭 I) X (it X n) n fun i => up X n i
  | 0 => .id X
  | n + 1 => (isMap_comp (n := (n + 1 : ℕ)) (isMap_iteratedShift_up X n) (isMap_up _) :)

theorem isMap_iteratedShift_up_symm (X : Cx p I) : ∀ n : ℕ, IsMap (𝟭 I) (it X n) X (-n) fun i => (up X n i).symm
  | 0 => .id X
  | n + 1 => (isMap_comp (n := -(n + 1 : ℕ)) (isMap_dn _) (isMap_iteratedShift_up_symm X n) :)

theorem quasiIso_up_and_symm (X : Cx p I) (i) : ∀ n, IsQuasiIsomorphism (up X n i) ∧ IsQuasiIsomorphism (up X n i).symm
  | 0 => ⟨quasiIso_id (M := X.M i), quasiIso_id (M := X.M i)⟩
  | n + 1 => let ⟨a, b⟩ := quasiIso_up_and_symm X i n; ⟨⟨a.1, a.2⟩, b.1, b.2⟩

def iteratedShiftMap {f : ∀ i, X.M i → Y.M i} (h : IsMap (𝟭 I) X Y e f) (m n : ℕ) (s : m = n + e) : it X m ⟶ it Y n :=
  ⟨fun i x => up Y n i (f i ((up X m i).symm x)), isMap_comp (isMap_comp (isMap_iteratedShift_up_symm X m) h rfl) (isMap_iteratedShift_up Y n)⟩

theorem quasiIso_iteratedShiftMap {f : ∀ i, X.M i → Y.M i} (h : IsMap (𝟭 I) X Y e f) (m n s) (q : ∀ i, IsQuasiIsomorphism (f i)) : ∀ i, IsQuasiIsomorphism ((iteratedShiftMap h m n s).fn i) :=
  (quasiIso_comp_of_isMap (isMap_comp (isMap_iteratedShift_up_symm X m) h rfl) (isMap_iteratedShift_up Y n) (quasiIso_comp_of_isMap (isMap_iteratedShift_up_symm X m) h (fun i => (quasiIso_up_and_symm X i m).2) q) (fun i => (quasiIso_up_and_symm Y i n).1) :)

theorem iteratedShiftMap_comp {f : ∀ i, X.M i → Y.M i} {g : ∀ i, Y.M i → Z.M i} (h : IsMap (𝟭 I) X Y e f) (k : IsMap (𝟭 I) Y Z e' g) :
    ∃ l m n s t u, iteratedShiftMap (isMap_comp h k rfl) l n u = iteratedShiftMap h l m s ≫ iteratedShiftMap k m n t :=
  ⟨e.toNat + e'.toNat, (-e).toNat + e'.toNat, (-e).toNat + (-e').toNat, by omega, by omega, by omega,
    complexHomMk_ext fun i _ => congrArg (fun y => up Z _ i (g i y)) ((up Y _ i).symm_apply_apply _).symm⟩

theorem exists_diff (e : ℤ) : ∃ m n : ℕ, m = n + e := ⟨e.toNat, (-e).toNat, by omega⟩

variable [Fact p.Prime]

def shLift (a : GammaLift X) : GammaLift (sh X) := .ofIso ((DiagramSuspension I).obj a.sp) (shIso X ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso a.iso ≪≫ τ p a.sp)

theorem roof_shift_iff (f : X ⟶ Y) : ComesFromRoof (shLift a) (shLift b) (shMap f) ↔ ComesFromRoof a b f := by
  rw [shLift, shLift, roof_ofIso_ofIso_iff, ComesFromRoof, ← spherical_suspension_iff (A := a.sp)]
  simp [shIso_nat_assoc]

theorem roof_shLift_of_br (s : SuspSq p b.sp c.sp) (t : ExactCornerSquare Y Z) (k : t.δ ≫ c.iso.hom = b.iso.hom⟦(1 : ℤ)⟧' ≫ conn s) {f g} (h : ComesFromRoof a b f)
    (br : t.Br f g) : ComesFromRoof (shLift a) c g := by
  rw [shLift, roof_ofIso_left_iff, br.eq]
  simpa [k] using sp_comp ((spherical_suspension_iff _).2 h) (spherical_conn s)

theorem roof_shLift_self_of_suspSq {A E : I ⥤ GSp} (s : SuspSq p A E) {f g} (h : ComesFromRoof a (.self p A) f) (br : s.sq.Br f g) : ComesFromRoof (shLift a) (.self p E) g :=
  roof_shLift_of_br (b := .self p A) (c := .self p E) s s.sq (by rw [GammaLift.self_iso, GammaLift.self_iso]; exact (conn_spec s).symm) h br

theorem gammaSpherical_shiftLift (a : GammaLift X) : GSph a (shLift a) 1 fun _ x => x := by
  obtain ⟨P, c, t, q, fr, qt, qq, ht, hq, k⟩ := exists_freeLift a
  have := (isIso_complexToDerived_map_iff t).2 qt
  have := (isIso_complexToDerived_map_iff q).2 qq
  obtain ⟨c', rt, rq⟩ : ∃ c', ComesFromRoof c' a t ∧ ComesFromRoof c' (.self p a.sp) q := by
    refine ⟨.ofIso a.sp (asIso ((cxD p I).map t) ≪≫ a.iso), by simpa [roof_ofIso_left_iff] using spherical_id _, ?_⟩
    rw [roof_ofIso_left_iff, GammaLift.self_iso]
    change Spherical a.sp a.sp (_ ≫ (cxD p I).map q ≫ (chainComplexDerivedIso p a.sp).hom)
    simpa [← k] using spherical_id _
  obtain ⟨E, s, i⟩ : ∃ (E : _) (s : SuspSq p a.sp E), IsIso (conn s) := ⟨_, std p a.sp, inferInstance⟩
  have := IsIso.of_isIso_fac_right (conn_spec s).symm
  obtain ⟨g, br⟩ := s.sq.exists_isNullHomotopyDifference fr q
  have qg := (isIso_complexToDerived_map_iff g).1 (by rw [br.eq]; infer_instance)
  have h₁ := (roof_shLift_self_of_suspSq s rq br).gSph_of_roof
  obtain ⟨l, r, hl, hr, eg⟩ := br
  have h₂ : GSph c (shLift c') 1 fun _ x => x := .cancel_target (isMap_up P) h₁ qg ((hq.square s hl hr).congr fun i x => (eg i x).symm)
  exact .cancel_source ht qt (isMap_up X) (h₂.comp ((roof_shift_iff t).2 rt).gSph_of_roof)

def iteratedShiftLift (a : GammaLift X) : ∀ n, GammaLift (it X n)
  | 0 => a
  | n + 1 => shLift (iteratedShiftLift a n)

theorem spherical_iteratedShiftLift (a : GammaLift X) : ∀ n : ℕ, GSph a (iteratedShiftLift a n) n fun i => up X n i
  | 0 => .id a
  | n + 1 => (spherical_iteratedShiftLift a n).comp (gammaSpherical_shiftLift _)

omit [Fact p.Prime] in
theorem spherical_of_iteratedShiftMap {f : ∀ i, X.M i → Y.M i} (h : IsMap (𝟭 I) X Y e f) {m n : ℕ} (s) {a' : GammaLift (it X m)} {b' : GammaLift (it Y n)}
    (ha : GSph a a' m fun i => up X m i) (hb : GSph b b' n fun i => up Y n i) (k : GSph a' b' 0 (iteratedShiftMap h m n s).fn) : GSph a b e f := by
  refine .cancel_target h hb (fun i => (quasiIso_up_and_symm Y i n).1) ?_
  rw [show e + n = m + 0 by omega]
  exact (ha.comp k).congr fun i x => congrArg (fun y => up Y n i (f i y)) ((up X m i).symm_apply_apply x)

theorem roof_iteratedShift_of_roof_iteratedShift {f : ∀ i, X.M i → Y.M i} {h : IsMap (𝟭 I) X Y e f} {m' n' s'} (m n s) (r : ComesFromRoof (iteratedShiftLift a m) (iteratedShiftLift b n) (iteratedShiftMap h m n s)) :
    ComesFromRoof (iteratedShiftLift a m') (iteratedShiftLift b n') (iteratedShiftMap h m' n' s') := by
  have k (m n s m' n' s') (l : m ≤ m') : ComesFromRoof (iteratedShiftLift a m') (iteratedShiftLift b n') (iteratedShiftMap h m' n' s') ↔ ComesFromRoof (iteratedShiftLift a m) (iteratedShiftLift b n) (iteratedShiftMap h m n s) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
    obtain rfl : n' = n + k := by omega
    clear l
    induction k with
    | zero => rfl
    | succ k ih => exact (roof_shift_iff (iteratedShiftMap h (m + k) (n + k) (by omega))).trans (ih _)
  exact (le_total m m').elim (fun l => (k _ _ s _ _ s' l).2 r) fun l => (k _ _ s' _ _ s l).1 r

theorem spherical_iff_roof_iteratedShift {f : ∀ i, X.M i → Y.M i} (h : IsMap (𝟭 I) X Y e f) (m n s) :
    GSph a b e f ↔ ComesFromRoof (iteratedShiftLift a m) (iteratedShiftLift b n) (iteratedShiftMap h m n s) := by
  refine ⟨fun k => ?_, fun k => spherical_of_iteratedShiftMap h s (spherical_iteratedShiftLift a m) (spherical_iteratedShiftLift b n) k.gSph_of_roof⟩
  induction k generalizing m n with
  | toCx a => exact roof_iteratedShift_of_roof_iteratedShift 0 0 rfl (.of_span (a := a.onMid) (b := a) (𝟙 a.sp) (𝟙 a.mid) (fun i _ => chainsFn_id a.sp i _) rfl)
  | toSp a => exact roof_iteratedShift_of_roof_iteratedShift 0 0 rfl (.of_span (a := a.onMid) (b := .self p a.sp) (𝟙 a.sp) (complexHomMk a.quasiIso_toSpace.1) (fun i _ => chainsFn_id a.sp i _) rfl)
  | @strict A B φ => exact roof_iteratedShift_of_roof_iteratedShift 0 0 rfl (.of_span (a := .self p A) (b := .self p B) φ (stableChainHom p φ) (fun _ _ => rfl) rfl)
  | square t k l r ih => exact roof_iteratedShift_of_roof_iteratedShift 1 0 rfl (roof_shLift_self_of_suspSq t (ih k.isMap 0 0 rfl) ⟨_, _, l, r, fun _ _ => rfl⟩)
  | @htpy X Y a b e f g k z ih =>
    have := (((isMap_iteratedShift_up_symm X m).comp_null z rfl).comp (n := 0) (isMap_iteratedShift_up Y n))
    rw [ComesFromRoof, complexToDerived_map_eq_of_null (f := iteratedShiftMap h m n s) (g := iteratedShiftMap k.isMap m n s) (this.congr fun i x => map_sub (up Y n i) _ _)]
    exact ih _ _ _ _
  | comp u v x y =>
    obtain ⟨l, m, n, s, t, w, e⟩ := iteratedShiftMap_comp u.isMap v.isMap
    exact roof_iteratedShift_of_roof_iteratedShift l n w (e ▸ (x _ l m s).comp (y _ m n t))
  | cancel_target u v q _ x y =>
    obtain ⟨l, m, n, s, t, w, e⟩ := iteratedShiftMap_comp u v.isMap
    exact roof_iteratedShift_of_roof_iteratedShift l m s (ComesFromRoof.left (e ▸ y _ l n w) (x v.isMap m n t) (quasiIso_iteratedShiftMap _ _ _ _ q))
  | cancel_source u q v _ x y =>
    obtain ⟨l, m, n, s, t, w, e⟩ := iteratedShiftMap_comp u.isMap v
    exact roof_iteratedShift_of_roof_iteratedShift m n t (ComesFromRoof.right (e ▸ y _ l n w) (x u.isMap l m s) (quasiIso_iteratedShiftMap _ _ _ _ q))

theorem exists_desusp (c : GammaLift (sh X)) : ∃ a : GammaLift X, GSph a c 1 fun _ x => x := by
  obtain ⟨F, ⟨e⟩, -, -, h⟩ := exists_suspHo (p := p) (I := I)
  have ex {X Y : Cx p I} {f} (h : IsDiagramQuasiIso X Y f) (i) : ExactAt (X.M i) 0 ↔ ExactAt (Y.M i) 0 :=
    IsQuasiIsomorphism.exactAt_iff (f := lm h.1.1 i) (h.2 i) (isHom h.1 i) (X.isDG i) (Y.isDG i) 0
  obtain ⟨A', ⟨u⟩⟩ := h c.sp fun i => (Tot.exactAt_iff ((ch (ZMod p)).obj (c.sp.obj i)) 0).2 <| (ex c.quasiIso_toSpace i).1 <| (ex c.quasiIso_toComplex i).2
    fun x m _ => ⟨0, (map_zero _).trans (Eq.symm (((X.isDG i).neg (0 - 1) (by omega)).le m))⟩
  obtain ⟨A, ⟨v⟩⟩ := (Localization.essSurj (toHo p I) (stableHomologyEquivalences p I)).mem_essImage A'
  have w : (toHo p I).obj ((DiagramSuspension I).obj A) ≅ (toHo p I).obj c.sp := (e.app A).symm ≪≫ F.mapIso v ≪≫ u
  obtain ⟨θ, k⟩ : ∃ θ : (chD (ZMod p) I).obj ((DiagramSuspension I).obj A) ≅ (chD (ZMod p) I).obj c.sp, Spherical _ _ θ.hom := by
    have one (B) : chMap (𝟙 ((toHo p I).obj B)) = 𝟙 _ := by rw [← (toHo p I).map_id, chMap_map, (chD _ I).map_id]
    exact ⟨⟨chMap w.hom, chMap w.inv, by rw [← chMap_comp, w.hom_inv_id, one], by rw [← chMap_comp, w.inv_hom_id, one]⟩,
      (spherical_iff _).2 ⟨_, rfl⟩⟩
  obtain ⟨ε, hε⟩ : ∃ ε, (shiftFunctor _ (1 : ℤ)).mapIso ε = (shIso X).symm ≪≫ c.iso ≪≫ θ.symm ≪≫ (τ p A).symm :=
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (D (ZMod p) I) (1 : ℤ))).isoEquiv.surjective _
  have r : ComesFromRoof (shLift (.ofIso A ε)) c (𝟙 _) := by
    rw [shLift, roof_ofIso_left_iff, GammaLift.ofIso_iso]
    change Spherical ((DiagramSuspension I).obj A) c.sp ((shIso X ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso ε ≪≫ τ p A).inv ≫ _)
    simpa [hε] using k
  exact ⟨_, (gammaSpherical_shiftLift _).comp r.gSph_of_roof⟩

theorem exists_down : ∀ (n : ℕ) (c : GammaLift (it X n)), ∃ a : GammaLift X, GSph a c n fun i => up X n i
  | 0, c => ⟨c, .id c⟩
  | n + 1, c => let ⟨b, h⟩ := exists_desusp c; let ⟨a, k⟩ := exists_down n b; ⟨a, k.comp h⟩

end SphericalLifts
end ArtinAllFields.GammaSpaceModel
