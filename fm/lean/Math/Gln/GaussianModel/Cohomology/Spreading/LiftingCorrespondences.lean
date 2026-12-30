import Gln.GaussianModel.Cohomology.Spreading.Family
import Gln.GaussianModel.Cohomology.Lifting.Main
import Gln.GaussianModel.Cohomology.Motive.ScalarExtension
import Gln.GaussianModel.Cohomology.Motive.FieldExtension

noncomputable section

namespace GaussianCohomology.Spread

open RamanujanBound Variety Function GaussianFoundations.Laurent ClassSpace CorrespondenceSpace Lift

variable {k K R F : Type} [Field k] [Field K] [OpField R] [Algebra k R] [OpField F] [Algebra K F] {T U X : Variety k} {T' X' Y : Variety K}
  [T.Projective] [T.IsSmooth] [X.Projective] [X.IsSmooth] [T'.Projective] [T'.IsSmooth] [X'.Projective] [X'.IsSmooth] [Y.Projective] [Y.IsSmooth]

omit [T.Projective] [T.IsSmooth] [X.Projective] [X.IsSmooth] in
theorem map_assoc {k₁ k₂ k₃ : Type} [Field k₁] [Field k₂] [Field k₃] {A : Variety k₁} {B : Variety k₂} {C : Variety k₃} (f : Map A X) (g : Map B A) (h : Map C B) :
    f.comp (g.comp h) = (f.comp g).comp h := rfl

theorem dot_triple (G : CorrespondenceSpace T T R) (a : ClassSpace X R) (φ ψ : CorrespondenceSpace T X R) : G ⬝ ψᵀ ⊚ mult a ⊚ φ =
    chi (pull ((T.fst T).prodMap (.id X)) φ * (pull ((T.snd T).prodMap (.id X)) ψ * (G ⊠ a))) := by
  rw [mult_comp, CorrespondenceSpace.comp_def, dot_push, dot_def, transpose_def, cross_eq_mul]
  congr 1
  simp [Map.prodMap]
  ring

variable [Algebra k K] [Algebra k F] [IsScalarTower k K F] {t : Unit → K} {f : X.Form} {e : Map T' T} {e' : Map X' X} {p : Map Y X'} {inv : Map Y Y}
  [p.Linear] [inv.Linear]

theorem Degeneration.exists_lift (D : Degeneration f.val (e'.comp p) inv t) (g : e.Ground (algebraMap k K)) (g' : e'.Ground (algebraMap k K))
    {i : R →ₒ[k] F} (r : IsRational K i) [(X.cut (.span {f.val})).IsSmooth] {φ : CorrespondenceSpace T X R} (z : pull ((Map.id T).prodMap (X.cutMap (.span {f.val}))) φ = 0) :
    ∃ (E : Ext K F) (ψ : CorrespondenceSpace T' Y E), ∀ G a, map E.emb.alg (change (g.prodMap g) i.toRingHom G) ⬝
      (ψ - pull ((Map.id T').prodMap inv) ψ)ᵀ ⊚ mult (pull p (map E.emb.alg (change e' i.toRingHom a))) ⊚ ψ = G ⬝ φᵀ ⊚ mult a ⊚ φ := by
  obtain ⟨j, _, j₁, j₂, gen⟩ := generic_prod g D.generic
  obtain ⟨J, _, J₁, J₂, gen'⟩ := generic_prod (g.prod g) D.generic
  let 𝒳 : Family k t := ⟨gen, .of_injective (regular_snd D.flat)⟩
  let 𝒱 : Family k t := ⟨gen', .of_injective (regular_snd D.flat)⟩
  let hom (u : Map (T.prod T) T) (u' : Map (T'.prod T') T') (c : Map D.P D.P) (c' : Map Y Y) [u.Linear] [u'.Linear] [c.Linear] [c'.Linear]
      (a : u.comp (g.prodMap g) = e.comp u') (b : c.comp D.j = D.j.comp c') (x : ∀ a, c.ring (D.x.val a) = D.x.val a) : 𝒱.Hom 𝒳 :=
    ⟨u.prodMap c, u'.prodMap c', show (u.prodMap c).comp J = j.comp (u'.prodMap c') from Map.prod_ext
      (by rw [map_assoc _ j, j₁, ← map_assoc, Map.fst_pair, map_assoc, Map.fst_pair]; exact Motive.square_comp a J₁)
      (by rw [map_assoc _ j, j₂, ← map_assoc, Map.snd_pair, map_assoc, Map.snd_pair]; exact Motive.square_comp b J₂),
      fun a => congr(($(Map.snd_pair (u.comp (fst ..)) (c.comp (snd (T.prod T) _)))).ring (D.x.val a)).trans (congrArg (snd (T.prod T) D.P).ring (x a))⟩
  let p₁ := hom (fst ..) (fst ..) (.id _) (.id _) (g.fst_prodMap g) rfl fun _ => rfl
  let p₂ := hom (snd ..) (snd ..) (.id _) (.id _) (g.snd_prodMap g) rfl fun _ => rfl
  let p₃ := hom (snd ..) (snd ..) D.ι inv (g.snd_prodMap g) D.ι_j D.ι_x
  let ρ : Map 𝒳.P D.P := (T.snd _).comp 𝒳.fromSpecial
  let ρ' : Map 𝒱.P D.P := ((T.prod T).snd _).comp 𝒱.fromSpecial
  have val (u : Map (T.prod T) T) (c : Map D.P D.P) [u.Linear] [c.Linear] (q : 𝒱.Hom 𝒳) (h : q.total = u.prodMap c) (a) :
      q.special.ring (ρ.ring a) = ρ'.ring (c.ring a) :=
    congrArg 𝒱.fromSpecial.ring (congr(($h).ring ((T.snd _).ring a)).trans congr(($(Map.snd_pair (u.comp (fst ..)) (c.comp (snd (T.prod T) _)))).ring a))
  have kill {V : Variety k} (u : Map V D.P) (h : u.ring (D.x.val (some ())) = 0) : u.ring D.w.val * u.ring D.w'.val = 0 :=
    map_mul u.ring .. ▸ zero_dvd_iff.1 (h ▸ map_dvd u.ring D.mul)
  have x₁ : ρ.ring (D.x.val (some ())) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  have x₁' : ρ'.ring (D.x.val (some ())) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  let Z : Lift.Component 𝒳.P := ⟨.span {(ρ.form D.w).val}, .span {(ρ.form D.w').val},
    by rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]; exact Set.mem_of_eq_of_mem (kill ρ x₁) (zero_mem _),
    (((Map.id T).prodMap D.π).comp 𝒳.fromSpecial).comp (cutMap _ _)⟩
  have out {V : Variety k} (u : Map V 𝒳.P) (y) : u.pt y ∈ 𝒳.P.zeros Z.J ↔ u.ring (ρ.ring D.w'.val) ∈ y.ideal :=
    (Ideal.span_singleton_le_iff_mem _).trans (u.mem_pt (ρ.form D.w').mem)
  have vanishes : Z.Vanishes φ := by
    let c := ρ.comp (cutMap _ Z.I)
    let I := Ideal.span {((D.π.comp c).form f).val}
    obtain ⟨b, _, w⟩ := exists_between (D.π.comp c) (.span {f.val}) I (by rw [Ideal.map_span, Set.image_singleton]; rfl)
    refine Z.vanishes_of_pull I (fun y m => (Ideal.span_singleton_le_iff_mem _).2 ?_) ((Map.id T).prodMap (X.cutMap _))
      (((((T.fst _).comp 𝒳.fromSpecial).comp (cutMap _ Z.I)).comp (cutMap _ I)).pair b) (by simp [Map.prodMap, Z, w, c, ρ]) z
    have w : c.ring D.w.val = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    have : c.ring (D.x.val none) * c.ring (D.π.ring f.val) ∈ y.ideal := by rw [← map_mul, ← D.add, map_add, w, zero_add]; exact (out _ y).1 m
    refine (y.isPrime.mem_or_mem this).resolve_left fun n => y.relevant <| (pullSystem c D.x).irr_le.trans <| y.isPrime.radical_le_iff.2 <|
      Ideal.span_le.2 <| Set.range_subset_iff.2 <| Option.forall.2 ⟨n, fun _ => ?_⟩
    exact Set.mem_of_eq_of_mem ((congrArg (cutMap _ Z.I).ring x₁).trans (map_zero _)) y.ideal.zero_mem
  have : 𝒳.Y.IsSmooth := inferInstanceAs (T'.prod Y).IsSmooth
  have : 𝒱.Y.IsSmooth := inferInstanceAs ((T'.prod T').prod Y).IsSmooth
  have : 𝒱.fromSpecial.FiniteTor := (Map.cuts_cutMap _).finiteTor_divisor (s := 𝒱.x.line.form 1) fun y _ =>
      (RingTheory.Sequence.isWeaklyRegular_singleton_iff ..).2 <| by
    have := 𝒱.flat y trivial
    rwa [show ⇑(y.stalkMap (LinearMap.lsmul _ _ (𝒱.x.line.val 1))) = (𝒱.x.line.val 1 • ·) from
      funext (LocalizedModule.induction_on fun _ _ => (LocalizedModule.map_mk ..).trans (LocalizedModule.smul'_mk ..).symm)] at this
  obtain ⟨E, ψ, L⟩ := Lift.exists_lift 𝒳 Z vanishes r
  refine ⟨E, ψ, fun G a => ?_⟩
  let b : Map 𝒱.X _ := (Map.id (T.prod T)).prodMap D.π
  have gen : ClassSpace.generic 𝒱.j i.alg (pull b (G ⊠ a)) = change (g.prodMap g) i.toRingHom G ⊠ pull p (change e' i.toRingHom a) := by
    have := 𝒱.generic.finiteTor
    have := Map.finiteTor_smooth (X := ((T.prod T).prod X).extend K) (b.baseChange K)
    rw [generic_pull, generic_eq (b.comp 𝒱.j) _ ((g.prod g).prod g') ((Map.id _).prodMap p)
      (Motive.square_pair (g.prod g) g' (w := J) (q := D.π.comp (snd ..)) (q' := p.comp (snd ..)) J₁
        (Motive.square_comp D.π_j J₂)).symm, cross_eq_mul]
    refine (congrArg _ (change_pull_mul ((g.prod g).prod g') (g.prod g) g' (e := i.toOpHom)
      (fun c => (i.commutes' c).trans (IsScalarTower.algebraMap_apply ..)) ((g.prod g).fst_prodMap g') ((g.prod g).snd_prodMap g') G a)).trans ?_
    simp [cross_eq_mul, Map.prodMap]
  obtain ⟨ν, s, H⟩ := L.two p₁ p₂
  obtain ⟨ν', s', H'⟩ := L.two p₁ p₃
  replace H := H (pull b (G ⊠ a))
  replace H' := H' (pull b (G ⊠ a))
  rw [← push_id (pull 𝒱.fromSpecial _), s'.outside (.id _) fun y => by
    rw [out, out]
    exact (y.isPrime.mem_or_mem_of_mul_eq_zero (kill ρ' x₁')).symm.imp (Set.mem_of_eq_of_mem (val _ _ p₁ rfl _))
      (Set.mem_of_eq_of_mem ((val _ _ p₃ rfl _).trans (congrArg _ D.ι_w)))] at H'
  let I := Ideal.span {(ρ'.form D.w).val}
  obtain ⟨b₁, _, w₁⟩ := exists_between p₁.special Z.I I (Ideal.map_le_iff_le_comap.2 ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span (val _ _ p₁ rfl _))))
  obtain ⟨b₂, _, w₂⟩ := exists_between p₂.special Z.I I (Ideal.map_le_iff_le_comap.2 ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span (val _ _ p₂ rfl _))))
  let σ := (Map.id (T.prod T)).prodMap D.s
  obtain ⟨θ, _, id, w⟩ : ∃ (θ : Map ((T.prod T).prod X) (𝒱.P.cut I)) (_ : θ.Linear), θ.Identifies ∧ (𝒱.fromSpecial.comp (cutMap _ I)).comp θ = σ := by
    have : D.P.Homog (.span {D.x.val (some ())}) := inferInstanceAs (D.P.Homog (.span {(D.x.form _).val}))
    have P := (presents_id (T.prod T)).prod D.presents
    simp only [Ideal.map_bot, bot_sup_eq, Ideal.map_sup, Ideal.map_span, Set.image_singleton] at P
    have P := Presents.toCut (f := σ) (I := .span {𝒱.x.line.val 1}) (J := .span {((snd (T.prod T) _).form D.w).val}) P
    rw [Ideal.map_span, Set.image_singleton] at P
    exact ⟨_, ⟨Map.Linear.commutes (f := σ)⟩, Presents.identifies (I := I) P, rfl⟩
  have := id.finiteTor
  have back (u : Map (T.prod T) T) [u.Linear] {c} (h : (𝒳.fromSpecial.comp (cutMap _ Z.I)).comp c = (u.prodMap (.id _)).comp (𝒱.fromSpecial.comp (cutMap _ I))) :
      (Z.g.comp c).comp θ = u.prodMap (.id X) :=
    (congrArg ((Map.id T).prodMap D.π).comp (congr(($h).comp θ).trans (congrArg (u.prodMap (.id _)).comp w))).trans
      (by simp [σ, Map.prodMap, ← Maps.comp_assoc D.π, D.π_s])
  rw [pull_pull b, s.pull I b₁ b₂ w₁ w₂ fun y m => .inl <| (out ..).2 <| Set.mem_of_eq_of_mem (val _ _ p₁ rfl _) <| Module.annihilator_le_of_mem_support m <|
    (Submodule.mem_annihilator_span_singleton ..).2 ((mul_comm ..).trans (kill ρ' x₁'))] at H
  conv_rhs at H => rw [← id.push_pull (act _ φ _), chi_push, pull_cap, pull_cap, act_eq_mul, act_eq_mul, pull_pull,
    back (fst ..) (congrArg 𝒳.fromSpecial.comp w₁), back (snd ..) (congrArg 𝒳.fromSpecial.comp w₂),
    show ((b.comp 𝒱.fromSpecial).comp (cutMap _ I)).comp θ = .id _ from (congrArg b.comp w).trans (by simp [b, σ, Map.prodMap, ← Maps.comp_assoc D.π, D.π_s]), pull_id]
  rw [gen, act_eq_mul, act_eq_mul] at H H'
  rw [map_sub, map_sub, sub_apply, map_sub, dot_triple, dot_triple, dot_triple, ← map_pull, ← map_cross, pull_pull,
    show ((Map.id T').prodMap inv).comp ((T'.snd T').prodMap (.id Y)) = (T'.snd T').prodMap inv by simp [Map.prodMap]]
  exact congr($H - $H').trans (sub_zero _)

end GaussianCohomology.Spread
