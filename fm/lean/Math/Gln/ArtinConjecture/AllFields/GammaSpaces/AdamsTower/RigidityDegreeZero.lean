import Gln.ArtinConjecture.AllFields.GammaSpaces.AdamsTower.Main
import Gln.ArtinConjecture.AllFields.GammaSpaces.AdamsTower.Shift
import Gln.ArtinConjecture.AllFields.GammaSpaces.AdamsTower.Collage
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.Comparison
open CategoryTheory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.AdamsTower
open Ch ArtinAllFields.SphereSpectrum Col

variable {p : ℕ} [Fact p.Prime] {I J : Type} [SmallCategory I] [SmallCategory J]

section
variable {S T X : Cx p I} {s : GammaLift S} {t : GammaLift T} {x : GammaLift X}

lemma gammaSpherical_comp (f : S ⟶ T) (g : T ⟶ X) (hf : GSph s t 0 f.fn) (hg : GSph t x 0 g.fn) : GSph s x 0 (f ≫ g).fn := hf.comp hg

lemma spherical_comp_iff_of_quasiIso (f : S ⟶ T) (g : T ⟶ X) (hg : GSph t x 0 g.fn) (q : ∀ i, IsQuasiIsomorphism (g.fn i)) : GSph s x 0 (f ≫ g).fn ↔ GSph s t 0 f.fn :=
  ⟨.cancel_target f.2 hg q, fun h => h.comp hg⟩

lemma spherical_congr_of_map_eq {f g : S ⟶ T} (h : (cxD p I).map f = (cxD p I).map g) : GSph s t 0 f.fn ↔ GSph s t 0 g.fn := by
  rw [gammaSpherical_iff_spherical, gammaSpherical_iff_spherical, h]

def midToComplex (x : GammaLift X) : x.mid ⟶ X := complexHomMk x.quasiIso_toComplex.1
def midToChains (x : GammaLift X) : x.mid ⟶ stableChainComplex p x.sp := complexHomMk x.quasiIso_toSpace.1
instance : IsIso ((cxD p I).map (midToComplex x)) := (isIso_complexToDerived_map_iff _).2 x.quasiIso_toComplex.2
instance : IsIso ((cxD p I).map (midToChains x)) := (isIso_complexToDerived_map_iff _).2 x.quasiIso_toSpace.2

lemma midToComplex_iso (x : GammaLift X) : (cxD p I).map (midToComplex x) ≫ x.iso.hom = (cxD p I).map (midToChains x) ≫ (chainComplexDerivedIso p x.sp).hom :=
  x.quasiIso_toComplex.iso.hom_inv_id_assoc _

lemma spherical_midToComplex_iff_midToChains (f : S ⟶ x.mid) : GSph s x 0 (f ≫ midToComplex x).fn ↔ GSph s (.self p x.sp) 0 (f ≫ midToChains x).fn :=
  (spherical_comp_iff_of_quasiIso f (midToComplex x) (.toCx x) x.quasiIso_toComplex.2).trans (spherical_comp_iff_of_quasiIso f (midToChains x) (.toSp x) x.quasiIso_toSpace.2).symm

lemma exists_through (h : S.Free) (f : S ⟶ X) (q : T ⟶ X) [IsIso ((cxD p I).map q)] :
    ∃ l : S ⟶ T, (cxD p I).map f = (cxD p I).map (l ≫ q) := by
  obtain ⟨l, hl⟩ := complexToDerived_map_surjective h ((cxD p I).map f ≫ inv ((cxD p I).map q))
  exact ⟨l, by simp [hl]⟩

lemma eq_comap {f g : S ⟶ T} (h : (cxD p I).map f = (cxD p I).map g) (u : J ⥤ I) :
    (cxD p J).map ((comapF p u).map f) = (cxD p J).map ((comapF p u).map g) := by
  obtain ⟨F, α, -⟩ := exists_derivedRestriction p u
  exact (NatIso.naturality_1 α f).symm.trans (Eq.trans (by rw [Functor.comp_map, Functor.comp_map, h]) (NatIso.naturality_1 α g))

lemma rigid_one (a : S ⟶ T) (ha : GSph s t 0 a.fn)
    (surj : ∀ k, Function.Surjective fun φ : _ ⟶ (cxD p I).obj ((sh k).obj X) => (cxD p I).map a ≫ φ)
    (inj : ∀ k, 1 ≤ k → Function.Injective fun φ : _ ⟶ (cxD p I).obj ((sh k).obj X) => (cxD p I).map a ≫ φ)
    (f : T ⟶ X) (h : GSph s x 0 (a ≫ f).fn) : GSph t x 0 f.fn := by
  rw [gammaSpherical_iff_spherical] at ha h ⊢
  have e (k : ℕ) := (exists_shIso p I k).choose X ≪≫ (shiftFunctor _ (k : ℤ)).mapIso x.iso
  refine spherical_of_comp ha (fun n hn ψ => ?_) (fun n hn φ hφ => ?_) (by simpa using h)
  · lift n to ℕ using hn
    obtain ⟨φ, hφ⟩ := surj n (s.iso.hom ≫ ψ ≫ (e n).inv)
    beta_reduce at hφ
    exact ⟨t.iso.inv ≫ φ ≫ (e n).hom, by simp [reassoc_of% hφ]⟩
  · lift n to ℕ using by omega
    have : (cxD p I).map a ≫ t.iso.hom ≫ φ = 0 := by simpa using hφ
    simpa using @inj n (by omega) (t.iso.hom ≫ φ ≫ (e n).inv) 0 (by simp [reassoc_of% this])
end

variable {u : I ⥤ J}

lemma exists_extLift {A : Cx p (Col u)} (hA : ∀ j (x : A.M (l j)), x = 0) (free : (A.comap (inr u)).Free) (s : GammaLift (A.comap (inr u))) :
    ∃ a : GammaLift A, ∀ {N} (b : GammaLift N) (f : A ⟶ N), GSph s (b.comap (inr u)) 0 ((comapF p (inr u)).map f).fn → GSph a b 0 f.fn := by
  obtain ⟨E, ⟨hE⟩, q, hq, qis⟩ : ∃ E : Col u ⥤ GSp, Nonempty (∀ j, IsInitial (E.obj (l j))) ∧
      ∃ q : A.comap (inr u) ⟶ stableChainComplex p (inr u ⋙ E), GSph s (.self p (inr u ⋙ E)) 0 q.fn ∧ ∀ i, IsQuasiIsomorphism (q.fn i) := by
    obtain ⟨E, hE, e⟩ : ∃ E : Col u ⥤ GSp, Nonempty (∀ j, IsInitial (E.obj (l j))) ∧ inr u ⋙ E = s.sp :=
      ⟨glue (X := (Functor.const J).obj (⊥_ GSp)) (U := s.sp) ⟨fun _ => initial.to _, fun _ _ _ => initial.hom_ext _ _⟩,
        ⟨fun _ => initialIsInitial⟩, rfl⟩
    refine ⟨E, hE, ?_⟩
    rw [e]
    obtain ⟨k, hk⟩ := exists_through free (𝟙 _) (midToComplex s)
    refine ⟨k ≫ midToChains s, (spherical_midToComplex_iff_midToChains k).1 ((spherical_congr_of_map_eq hk).1 (.id s)), (isIso_complexToDerived_map_iff _).1 ?_⟩
    rw [Functor.map_comp] at hk ⊢
    have := IsIso.of_isIso_fac_right hk.symm
    infer_instance
  let q' : A ⟶ stableChainComplex p E := collageDescRight hA q
  obtain ⟨a, ha⟩ := GSph.exists_source (.self p E) q'.2 <| Col.rec (fun j => ⟨fun x _ _ _ => ⟨0, (hA _ _).trans (hA _ _).symm⟩, fun y hy => by
    obtain ⟨z, hz⟩ := (acyclic_iff_tot (p := p) (E.obj (l j))).1 (fun i => ((hE j).isInitialObj (H (ZMod p) i)).isZero) y hy
    exact ⟨0, -z, map_zero _, by rw [map_neg, ← hz]; exact (add_neg_cancel _).symm⟩⟩) qis
  have key (B : Col u ⥤ GSp) (f : A ⟶ stableChainComplex p B) (hf : GSph s (.self p (inr u ⋙ B)) 0 ((comapF p (inr u)).map f).fn) :
      GSph a (.self p B) 0 f.fn := by
    obtain ⟨C, φ, σ, hσ, hn⟩ := GSph.exists_roof_null_of_free free hq qis hf
    let c : u ⋙ inl u ⋙ B ⟶ C := Functor.whiskerRight (edge u) B ≫ σ
    obtain ⟨Z, φ', σ', rfl, e, e', hσ'⟩ : ∃ (Z : Col u ⥤ GSp) (φ' : E ⟶ Z) (σ' : B ⟶ Z), inr u ⋙ Z = C ∧
        Functor.whiskerLeft (inr u) φ' ≍ φ ∧ Functor.whiskerLeft (inr u) σ' ≍ σ ∧ stableHomologyEquivalences p _ σ' :=
      ⟨glue c, natMk ⟨fun j => (hE j).to _, fun j _ _ => (hE j).hom_ext _ _⟩ φ fun _ => (hE _).hom_ext _ _,
        natMk (𝟙 (inl u ⋙ B)) σ fun i => (glue_edge c i).symm, rfl, .rfl, .rfl, Col.rec ((stableHomologyEquivalences p J).id_mem (inl u ⋙ B)) hσ⟩
    subst e e'
    rw [← spherical_comp_iff_of_quasiIso f (stableChainHom p σ') (.strict σ') ((quasiIso_chFn_iff_weakEquiv _).2 hσ'),
      spherical_congr_of_map_eq (complexToDerived_map_eq_of_null (null_of_inr hA (f ≫ stableChainHom p σ') (q' ≫ stableChainHom p φ') hn))]
    exact gammaSpherical_comp q' (stableChainHom p φ') ha (.strict φ')
  refine ⟨a, fun b f hf => ?_⟩
  obtain ⟨k, hk⟩ := exists_through (free_of_inr hA free) f (midToComplex b)
  rw [spherical_congr_of_map_eq hk, spherical_midToComplex_iff_midToChains]
  exact key _ _ ((spherical_midToComplex_iff_midToChains (x := b.comap (inr u)) ((comapF p (inr u)).map k)).1 ((spherical_congr_of_map_eq (eq_comap hk (inr u))).1 hf))

variable {T X X' : Cx p J} {S U U' : Cx p I} (a : S ⟶ T.comap u)

structure Good (c : X.comap u ⟶ U) (P : Prop) : Prop where
  surj (h) : ∃ g : T ⟶ X, (cxD p I).map (a ≫ (comapF p u).map g ≫ c) = h
  inj (g g' : T ⟶ X) : P → (cxD p I).map (a ≫ (comapF p u).map g ≫ c) = (cxD p I).map (a ≫ (comapF p u).map g' ≫ c) →
    (cxD p J).map g = (cxD p J).map g'

def shC (k : ℕ) (c : X.comap u ⟶ U) : ((sh k).obj X).comap u ⟶ (sh k).obj U := (sh k).map c

variable {a} {t : GammaLift T} {s : GammaLift S}

lemma rigid_collage (hT : T.Free) (hS : S.Free) (ha : GSph s (t.comap u) 0 a.fn) {N : Cx p (Col u)} (m : GammaLift N)
    (hg : ∀ k, Good a (str ((sh k).obj N)) (1 ≤ k)) (f : T ⟶ N.comap (inl u))
    (hf : GSph s (m.comap (inr u)) 0 (a ≫ (comapF p u).map f ≫ str N).fn) : GSph t (m.comap (inl u)) 0 f.fn := by
  obtain ⟨A, hA, rfl⟩ := exists_zeroExt u S
  obtain ⟨s', hs'⟩ := exists_extLift hA hS s
  let a' : A ⟶ T.comap (proj u) := collageDescRight hA a
  suffices h : GSph (t.comap (proj u)) m 0 (collageDescLeft f).fn from h.comap (inl u)
  refine rigid_one a' (hs' _ a' ha) (fun k ψ => ?_) (fun k hk φ φ' e => ?_) _ (hs' m _ hf)
  · obtain ⟨h, rfl⟩ := complexToDerived_map_surjective (free_of_inr hA hS) ψ
    obtain ⟨g, e⟩ := (hg k).surj ((cxD p I).map ((comapF p (inr u)).map h))
    exact ⟨_, ((cxD p _).map_comp a' (collageDescLeft g)).symm.trans (complexToDerived_map_eq_of_null (null_of_inr hA _ _ (null_of_complexToDerived_map_eq hS e)))⟩
  · obtain ⟨g, rfl⟩ := complexToDerived_map_surjective (free_proj hT) φ
    obtain ⟨g', rfl⟩ := complexToDerived_map_surjective (free_proj hT) φ'
    obtain ⟨g, rfl⟩ := collageDescLeft_surjective g
    obtain ⟨g', rfl⟩ := collageDescLeft_surjective g'
    simp only [← Functor.map_comp] at e
    exact complexToDerived_map_eq_of_null (null_collageDescLeft_sub (null_of_complexToDerived_map_eq hT ((hg k).inj g g' hk (eq_comap e (inr u) :))))

lemma through_eq {c : X.comap u ⟶ U} {c' : X'.comap u ⟶ U'} {M : Cx p J} {q : M ⟶ X} {q' : M ⟶ X'} {ε}
    (w : (cxD p I).map ((comapF p u).map q ≫ c) ≫ ε = (cxD p I).map ((comapF p u).map q' ≫ c')) {g : T ⟶ X} {g' : T ⟶ X'} {k : T ⟶ M}
    (e : (cxD p J).map g = (cxD p J).map (k ≫ q)) (e' : (cxD p J).map g' = (cxD p J).map (k ≫ q')) :
    (cxD p I).map (a ≫ (comapF p u).map g ≫ c) ≫ ε = (cxD p I).map (a ≫ (comapF p u).map g' ≫ c') := by
  have h := eq_comap e u
  have h' := eq_comap e' u
  rw [(comapF p u).map_comp] at h h'
  simp only [(cxD p I).map_comp, Category.assoc] at w h h' ⊢
  rw [h, h', Category.assoc, Category.assoc, w]

lemma Good.transport (hT : T.Free) {c : X.comap u ⟶ U} {P} (h : Good a c P) {c' : X'.comap u ⟶ U'} {M : Cx p J} (q : M ⟶ X) (q' : M ⟶ X')
    [IsIso ((cxD p J).map q)] [IsIso ((cxD p J).map q')] (ε : (cxD p I).obj U ≅ (cxD p I).obj U')
    (w : (cxD p I).map ((comapF p u).map q ≫ c) ≫ ε.hom = (cxD p I).map ((comapF p u).map q' ≫ c')) : Good a c' P where
  surj ψ := by
    obtain ⟨g, hg⟩ := h.surj (ψ ≫ ε.inv)
    obtain ⟨k, hk⟩ := exists_through hT g q
    exact ⟨k ≫ q', by rw [← through_eq w hk rfl, hg]; simp⟩
  inj g g' hP e := by
    obtain ⟨k, hk⟩ := exists_through hT g q'
    obtain ⟨k', hk'⟩ := exists_through hT g' q'
    rw [← through_eq w rfl hk, ← through_eq w rfl hk', cancel_mono] at e
    have := h.inj _ _ hP e
    rw [hk, hk']
    simpa only [(cxD p J).map_comp, cancel_mono] using this

instance (k : ℕ) (q : X ⟶ X') [h : IsIso ((cxD p J).map q)] : IsIso ((cxD p J).map ((sh k).map q)) := by
  rw [isIso_complexToDerived_map_iff] at h ⊢
  exact fun j => ⟨(h j).1, (h j).2⟩

lemma exists_sh_iso (k : ℕ) {f : S ⟶ U} {f' : S ⟶ U'} (ε : (cxD p I).obj U ≅ (cxD p I).obj U')
    (w : (cxD p I).map f ≫ ε.hom = (cxD p I).map f') : ∃ ε : _ ≅ _, (cxD p I).map ((sh k).map f) ≫ ε.hom = (cxD p I).map ((sh k).map f') := by
  obtain ⟨e, he⟩ := exists_shIso p I k
  exact ⟨e U ≪≫ (shiftFunctor _ _).mapIso ε ≪≫ (e U').symm, (cancel_mono (e U').hom).1 (by simp [he, reassoc_of% (he f), ← w])⟩

lemma rigid_strict (hT : T.Free) (hS : S.Free) (ha : GSph s (t.comap u) 0 a.fn) {A : J ⥤ GSp} {W : I ⥤ GSp} (φ : u ⋙ A ⟶ W)
    (c : (stableChainComplex p A).comap u ⟶ stableChainComplex p W) (hc : c = stableChainHom p φ) (hg : ∀ k, Good a (shC k c) (1 ≤ k)) (f : T ⟶ stableChainComplex p A)
    (hf : GSph s (.self p W) 0 (a ≫ (comapF p u).map f ≫ c).fn) : GSph t (.self p A) 0 f.fn := by
  obtain ⟨B, rfl, rfl, e⟩ : ∃ B : Col u ⥤ GSp, inl u ⋙ B = A ∧ inr u ⋙ B = W ∧ Functor.whiskerRight (edge u) B ≍ φ :=
    ⟨glue φ, rfl, rfl, heq_of_eq (NatTrans.ext (funext (glue_edge φ)))⟩
  obtain rfl := eq_of_heq e
  obtain rfl : c = str (stableChainComplex p B) := hc
  exact rigid_collage hT hS ha (.self p B) hg f hf

theorem rigid_zero (hT : T.Free) (hS : S.Free) (ha : GSph s (t.comap u) 0 a.fn) {x : GammaLift X} {w : GammaLift U} {c : X.comap u ⟶ U}
    (hc : GSph (x.comap u) w 0 c.fn) (hg : ∀ k, Good a (shC k c) (1 ≤ k)) (f : T ⟶ X)
    (hf : GSph s w 0 (a ≫ (comapF p u).map f ≫ c).fn) : GSph t x 0 f.fn := by
  obtain ⟨w', φ, σ, -, hφ, hσ⟩ := hc.exists_roof_of_gammaSpherical
  have hf' : GSph s w' 0 (a ≫ (comapF p u).map f ≫ c).fn := hf.comp hσ.gSph_of_induces
  have e : (cxD p I).map (midToComplex (x.comap u) ≫ c) ≫ (w'.iso ≪≫ (chainComplexDerivedIso p w'.sp).symm).hom =
      (cxD p I).map (midToChains (x.comap u) ≫ stableChainHom p φ) := by
    rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq, Functor.map_comp_assoc, Functor.map_comp_assoc, chainComplexDerivedIso_nat, hφ,
      reassoc_of% (midToComplex_iso (x.comap u))]
  obtain ⟨c', hc', e⟩ : ∃ c' : (stableChainComplex p x.sp).comap u ⟶ stableChainComplex p w'.sp, c' = stableChainHom p φ ∧
      (cxD p I).map ((comapF p u).map (midToComplex x) ≫ c) ≫ (w'.iso ≪≫ (chainComplexDerivedIso p w'.sp).symm).hom =
        (cxD p I).map ((comapF p u).map (midToChains x) ≫ c') := ⟨_, rfl, e⟩
  obtain ⟨g, h⟩ := exists_through hT f (midToComplex x)
  rw [spherical_congr_of_map_eq h, spherical_midToComplex_iff_midToChains]
  refine rigid_strict hT hS ha (A := x.sp) φ c' hc' (fun k => ?_) _ ?_
  · obtain ⟨ε, hε⟩ := exists_sh_iso k _ e
    exact (hg k).transport hT ((sh k).map (midToComplex x)) ((sh k).map (midToChains x)) ε hε
  · rw [gammaSpherical_iff_spherical] at hf' ⊢
    rw [← through_eq e h rfl, GammaLift.self_iso]
    have (ψ : (cxD p I).obj S ⟶ _) : (ψ ≫ (w'.iso ≪≫ (chainComplexDerivedIso p w'.sp).symm).hom) ≫ (chainComplexDerivedIso p w'.sp).hom = ψ ≫ w'.iso.hom := by simp
    rwa [← this] at hf'

end ArtinAllFields.GammaSpaceModel.AdamsTower
