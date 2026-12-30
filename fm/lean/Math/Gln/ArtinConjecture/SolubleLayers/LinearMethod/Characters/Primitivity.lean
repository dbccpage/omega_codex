import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GaloisDataExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.CriticalPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LevelDescent
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.TaylorCoefficients
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.RegularPairs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Directions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))}

variable (P W T) in
def Places.Prim : Prop := ∀ Δ : P.Form W T, P.IsStrictGaloisForm 1 Δ → ∃ x, P.IsComm x ∧ Iwasawa.IsPrimitive (Δ (P.tup x))

namespace GaloisFormPrimitivity
open Iwasawa System

open Lines Expansion ValuationRingPoints in
theorem exists_taylor {t : Typ B.toZ} {fr : Frame t K} (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) (hS : Wide t K S) {A : Type} [Field A]
    [Algebra (Iwasawa W (Cl K.toSubgroup S)) A] {f} (hf : algebraMap (Iwasawa W (Cl K.toSubgroup S)) A = f) (nd : Mix.Nondeg f) {c : fr.Vec A}
    (cyc : ∀ i, Gal.IsCycle ((MatRep.ofChar (universalChar W K.toSubgroup S)).map f) (fr.place i).D (c i))
    (dual : ∀ i, ∃ h ∈ ((MatRep.ofChar (universalChar W K.toSubgroup S)).map f).localOneCocycles (Iwasawa W (Cl K.toSubgroup S)) (fr.place i),
      ∀ j, fr.place j = fr.place i → Gal.evalChainOnCocycle (c j) h = if j = i then 1 else 0) :
    ∃ (T : _) (k : S ⊆ T) (n : ℕ), IsLevel K T ∧ ∃ l ∈ DirectionsTrivialOn K T (pPlaces p), ∀ Δ : fr.Form T W, fr.IsXi Δ → Gal.app (f ∘ taylor k l n Δ) c ≠ 0 := open IsLocalRing in by
  obtain ⟨hS, ⟨z, hz⟩, -⟩ := hS
  have := zpFinite hS
  have rep := isRep_universalChar W hS
  have level : ∀ {n} {Q : Fin n → Marked p}, IsNew K S Q → (∀ i, toCl K.toSubgroup S (inK _ (Q i).φ) = 1) → ∃ T, Test K S T Q ∧
      (∀ w ∈ T \ (S ∪ primes K Q), ∀ φ : K.toSubgroup, w.IsFrob K φ → IsUnit (f (1 - of W (toCl _ S φ)))) ∧
      ∃ l ∈ DirectionsTrivialOn K T (pPlaces p), ∀ i, l (toCl _ _ (inK _ (Q i).τ)) = .ofAdd 1 ∧ l (toCl _ _ (inK _ (Q i).φ)) = 1 := fun {n Q} new test => by
    obtain ⟨g, e, inf, u⟩ := nd.rich
    obtain ⟨l, hl⟩ := ValuationRingPoints.exists_dir inf
    obtain ⟨χ, hχ⟩ : ∃ χ : Cl K.toSubgroup S →* ResidueField A, ∀ g, IsUnit (f (1 - of W g)) ↔ χ g ≠ 1 :=
      ⟨((residue A).comp f).toMonoidHom.comp (of W), fun g => by rw [← residue_ne_zero_iff_isUnit, map_sub, map_sub, map_one, map_one, sub_ne_zero]; exact ne_comm⟩
    obtain ⟨U, aux, deep, o⟩ := Aux.exists_onto hp (fr.defect ht hK hS hz).complex (hS.union (isPrimeSet_iUnion fun i => (Q i).w)) (ValuationRingPoints.rich_nontrivialLocus χ l e hl ((hχ _).mp u))
    choose h H using exists_takes (.id _) continuous_id hS new o
    obtain ⟨m, hm, e⟩ := (H 1 0).dir
    exact ⟨_, test_of (P := fun g => l g ≠ 1 ∧ χ g ≠ 1) hS new test aux deep l (fun _ => And.left) (H 0 1) fun _ => ⟨rfl, one_ne_zero⟩,
      fun w a φ b => (hχ _).mpr (aux_frob (P := fun g => l g ≠ 1 ∧ χ g ≠ 1) aux w a φ b).2, m, fun w h => hm w (hS.2 h), e⟩
  subst hf
  obtain ⟨r1, r2, s⟩ := ValuationRingPoints.regular nd (.id A) (algebraMap W (Iwasawa W (Cl K.toSubgroup S))) (fun _ => rfl) rfl
  obtain ⟨s1, s2⟩ := s _ (B.toZ.place_mem 1) (hS.2 (B.toZ.place_mem 1))
  obtain ⟨n, Q, new, cos, num⟩ := Gal.exists_num_ne_zero hp hS (isDeepCoset hS) (point_of ht hK hS hz (rep.base A) r1 r2 cyc dual) subset_rfl s1 s2
  obtain ⟨T, h, un, l, hl, e⟩ := level new fun i => toCl_test (cos i)
  refine ⟨T, h.le, n, h.level, l, hl, fun Δ hΔ => ?_⟩
  obtain ⟨Δ₀, u, g, ex⟩ := ValuationRingPoints.expansion hp ht hK hS h.level h.le (Set.subset_union_right.trans h.subset) new h.test hz hΔ
  replace num := num _ (g.map (hS.union (isPrimeSet_iUnion fun i => (Q i).w)).1 (primeSet_etale ht hK hS).stable (rep.mono Set.subset_union_left)
    (algebraMap _ A) (.id _) fun _ => rfl)
  have := (ex _).2 l hl c cyc
  simp only [Fintype.card_fin, dv, e, toAdd_ofAdd, toAdd_one, map_one, map_zero, neg_zero] at this
  rw [this, form, Finset.sum_eq_single_of_mem _ (Finset.mem_univ .univ) fun J _ n => by simp [Expansion.mono, n]]
  exact mul_ne_zero ((ex _).1 un).ne_zero (by simpa [Expansion.mono] using num)

theorem exists_cycles {Λ A : Type} [CommRing Λ] [CA.IsCNL Λ] [Field A] [Algebra Λ A] {ρ : MatRep K.toSubgroup Unit A} (rep : ρ.IsRep Λ S) (v) (o : P.G v → A) {a} (ne : o a ≠ 0) :
    ∃ c : Fin (P.a v) → P.G v →₀ A, (∀ i, Gal.val (c i) o = 0) ∧ ∀ i, ∃ h ∈ ρ.localOneCocycles Λ (B.place (P.g v)),
      ∀ j, Gal.val (c j) (fun g => h (GaloisDataExistence₂.locEquiv P v g) ()) = if j = i then 1 else 0 := by
  obtain ⟨m, n, D, u, _, pr, -, k⟩ := rep.exists_presents_local (B.place (P.g v))
  let U := (Matrix.of fun g => u (GaloisDataExistence₂.locEquiv P v g) ()).mulVecLin
  let N := D.mulVecLin.prod (.proj a ∘ₗ U)
  obtain ⟨x, ind⟩ := exists_linearIndependent_of_le_finrank (R := A) (M := N.ker) (n := P.a v) (by
    have a := N.finrank_range_add_finrank_ker
    have b := N.range.finrank_le
    simp [GaloisDataExistence₂.pDeg_eq] at a b k; omega)
  have sol (x : N.ker) : mvec D x.1 = 0 := congrArg Prod.fst x.2
  replace ind := ind.map' (U ∘ₗ N.ker.subtype) (LinearMap.ker_eq_bot.mpr fun x y e => Subtype.ext ((pr A).injOn (sol x) (sol y)
    (funext ((GaloisDataExistence₂.locEquiv P v).surjective.forall.mpr fun g => funext fun _ => congrFun e g))))
  rw [← span_flip_eq_top_iff_linearIndependent, ← Finsupp.range_linearCombination, LinearMap.range_eq_top] at ind
  choose c e using fun j => ind fun i => if j = i then 1 else 0
  refine ⟨fun j => c j - .single a (Gal.val (c j) o / o a), by simp [Gal.val, ne], fun i => ⟨_, (pr A).mapsTo (sol (x i)), fun j => ?_⟩⟩
  change Finsupp.linearCombination A (U (x i)) (_ - _) = _
  rw [map_sub, Finsupp.linearCombination_single, show U (x i) a = 0 from congrArg Prod.snd (x i).2, smul_zero, sub_zero, ← congrFun (e j) i]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, flip]

theorem exists_generic (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] :
    ∃ (A : Type) (_ : Field A) (_ : Algebra (Iwasawa W G) A), ∀ x : Iwasawa W G, algebraMap _ A x ≠ 0 ↔ IsPrimitive x := by
  obtain ⟨I, h⟩ : ∃ I : Ideal (Iwasawa W G), ∀ x, x ∉ I ↔ IsPrimitive x := ⟨(nilradical _).comap (mapCoeff G (IsLocalRing.residue W)), fun _ => .rfl⟩
  have : I.IsPrime := ⟨I.ne_top_iff_one.mpr ((h 1).mpr (.of_isUnit isUnit_one)), fun {x y} => by contrapose!; simp only [h]; exact isPrimitive_mul.mpr⟩
  exact ⟨I.ResidueField, inferInstance, inferInstance, fun x => Ideal.algebraMap_residueField_eq_zero.not.trans (h x)⟩

theorem start (hp : p ≠ 2) (hK : Ground B K) (am : Ample K.toSubgroup S) (hS : Wide (halfSystemType B t) K S) : ∃ T, S ⊆ T ∧ IsLevel K T ∧ P.Prim T W := by
  have := zpFinite hS.level
  obtain ⟨A, _, _, gen⟩ := exists_generic (p := p) (W := W) (Cl K.toSubgroup S)
  obtain ⟨fr, e, hf⟩ := P.exists_frame t hK
  choose a ha using P.exists_far hK
  have inf (v) : ¬ IsOfFinOrder (toCl _ S (P.loc v (a v))) := fun h => by
    obtain ⟨χ, hχ⟩ := exists_crit true hK hS.level
    obtain ⟨f, hf⟩ := PointsOnArcs.descend hχ.toIsPt
    exact (ha v).inf _ _ _ _ hχ (hf _ ▸ f.toMonoidHom.isOfFinOrder h)
  have ne (v) := (gen _).mpr (isPrimitive_euler W (ValuationRingPoints.exists_dir (inf v)).choose_spec)
  have conj {w : Place p} (g : K.toSubgroup) {x : K.toSubgroup} (h : ↑x ∈ w.D) : ↑(g * x * g⁻¹) ∈ (g.1 • w).D := by rw [Place.mem_D_smul]; simpa [mul_assoc] using h
  have atp : ∀ w ∈ pPlaces p, ∃ g : K.toSubgroup, eps p g = 1 ∧ ↑g ∈ w.D ∧ IsUnit (algebraMap _ A (1 - of W (toCl _ S g))) := fun w h => by
    obtain ⟨v, g, hg, rfl⟩ := P.reps.surj w h
    refine ⟨_, ?_, conj ⟨g, hg⟩ (x := P.loc v (a v)) (B.mem_D.mpr ⟨_, rfl⟩), ?_⟩
    exacts [by simpa using (ha v).eps, by simpa using ne v]
  have nd : Mix.Nondeg (algebraMap (Iwasawa W (Cl K.toSubgroup S)) A) := by
    refine ⟨fun w h => ?_, fun w h => (atp w h).imp fun g h => by simpa only [h.1, Units.val_one, map_one] using h.2,
      (P.reps.surj _ (B.place_mem 1)).elim fun v _ => ⟨_, (ha v).eps, inf v, (ne v).isUnit⟩⟩
    by_cases m : w ∈ pPlaces p
    · exact (atp w m).imp fun _ => And.right
    obtain ⟨w', k, φ, l, hφ, hl⟩ := am.reach (S \ w.prime K) ⟨hS.level.1.diff (w.isPrimeSet_prime K).stable, fun v h =>
      ⟨hS.level.2 h, fun ⟨g, hg, e⟩ => m (((isLevel_pPlaces _).stable.smul_mem_iff hg).mp (e ▸ h))⟩⟩ ⟨Set.diff_subset, fun k => (k h).2 ⟨1, one_mem _, one_smul _ _⟩⟩
    obtain ⟨g, hg, rfl⟩ : w' ∈ w.prime K := by_contra fun n => k.2 ⟨k.1, n⟩
    lift g to K.toSubgroup using hg
    exact ⟨g⁻¹ * φ * g⁻¹⁻¹, by simpa using conj g⁻¹ hφ.mem_D, ((gen _).mpr (isPrimitive_euler W (l := l.comp (Cl.map le_rfl Set.diff_subset)) (by
      rw [map_mul (toCl _ _), map_mul (toCl _ _), map_inv _ g⁻¹, mul_inv_cancel_comm]; simpa using hl))).isUnit⟩
  replace ne (v) : algebraMap _ A (of W (toCl _ S (P.loc v (a v)))) - 1 ≠ 0 := by simpa using neg_ne_zero.mpr (ne v)
  choose c cyc h hh dual using fun v => exists_cycles ((isRep_universalChar W hS.level).base A) v (fun g => algebraMap _ A (of W (toCl _ S (P.loc v g))) - 1) (ne v)
  have pl (i) : fr.place (e i) = B.place (P.g i.1) := by rw [Frame.place, hf.base, B.place_eq]
  obtain ⟨T, k, n, hT, l, hl, H⟩ := exists_taylor hp (good B t) (hK.isOver t) hS rfl nd (c := fun i => P.glue c (e.symm i))
    (e.surjective.forall.mpr fun i => by
      classical
      rw [pl, e.symm_apply_apply]
      refine ⟨fun g h => by obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h); exact (GaloisDataExistence₂.locEquiv P _ y).2, ?_⟩
      refine (Finsupp.linearCombination_mapDomain ..).trans ((congrArg (Gal.val _) (funext fun s => ?_)).trans (cyc i.1 i.2))
      rw [Function.comp_apply, show Lines.inK _ _ = P.loc _ s from dif_pos _]
      simp [cobd, Matrix.mulVec, dotProduct])
    (e.surjective.forall.mpr fun ⟨v, i⟩ => by
      rw [pl]
      refine ⟨_, hh v i, e.surjective.forall.mpr fun ⟨v', j⟩ eq => ?_⟩
      obtain rfl := P.reps.inj v' v 1 (one_mem _) (by simpa [pl] using eq)
      rw [e.symm_apply_apply]
      exact (Finsupp.linearCombination_mapDomain ..).trans ((congrArg (Gal.val _) (funext fun s => congrArg (h v' i · ())
        (show Lines.inK _ _ = GaloisDataExistence₂.locEquiv P v' s from dif_pos _))).trans ((dual v' i j).trans (by simp))))
  refine ⟨T, k, hT, fun Δ hΔ => ?_⟩
  by_contra! z
  have := zpFinite hT
  let f := (PowerSeries.map (algebraMap _ A)).comp (ser (lower K.toSubgroup W k) l)
  have fo (v g) : f (of W (toCl _ T (P.loc v g))) = .C (algebraMap _ A (of W (toCl _ S (P.loc v g)))) := by
    simp [f, hl _ (B.place_mem _) (P.loc v g) (B.mem_D.mpr ⟨_, rfl⟩)]
  have := (hΔ.isForm hK hT isBranch_one fun _ _ _ _ => rfl).app_eq_zero' f (fun x h => by_contra fun n => z x h (.of_map_ne_zero f (fun a m => by
      have := (gen (algebraMap W _ a)).not_right.mpr fun h => h (by simp [(IsLocalRing.residue_eq_zero_iff a).mpr m])
      simp [f, this]) n))
    (fun v => ⟨a v, by simpa only [fo, map_sub, map_one] using (ne v).isUnit.map PowerSeries.C⟩) (c := fun v i => (c v i).mapRange PowerSeries.C (map_zero _))
    fun v i => by simpa [Gal.val_eq, Finsupp.support_mapRange_of_injective _ _ PowerSeries.C_injective, fo] using congrArg PowerSeries.C (cyc v i)
  rw [show P.glue (fun v i => (c v i).mapRange PowerSeries.C (map_zero _)) = fun i => (P.glue c i).mapRange PowerSeries.C (map_zero _) from funext fun i => Finsupp.mapDomain_mapRange _ (c i.1 i.2) _ (map_zero _) (map_add PowerSeries.C)] at this
  refine H _ (hf.isXi_iff.mpr hΔ) ((GaloisDataExistence₂.app_comp (fun g => PowerSeries.coeff n (f (Δ g))) e _).trans ?_)
  simpa only [Gal.app, Finsupp.support_mapRange_of_injective _ _ PowerSeries.C_injective, Finsupp.mapRange_apply, ← map_prod, map_sum, PowerSeries.coeff_C_mul,
    map_zero, Function.comp_apply, e.symm_apply_apply] using congrArg (PowerSeries.coeff n) this

theorem rebase {R I G ι : Type} [CommRing R] [CA.IsCNL R] [Fintype ι] [DecidableEq ι] {F : Families R R I Unit} {e e' : G → I} {Δ Δ' : (ι → G) → R}
    (h : Gal.IsDet F e Δ) (h' : Gal.IsDet F e' Δ') {x : ι → G} (eq : ∀ i, ∀ b ∈ F R, b (e' (x i)) () = b (e (x i)) ()) : Δ x ∣ Δ' x := by
  obtain ⟨n, _, _, D, u, P, h⟩ := h
  let Θ (y : ι → I) := (D.fromRows (.of fun i => u (y i) ())).det
  obtain ⟨r, k⟩ := Gal.IsDet.factor (Δ := fun g => Θ (e' ∘ g)) ⟨n, _, _, D, u, P, fun _ => rfl⟩ h'
  suffices ∀ s : Finset ι, Θ (s.piecewise (e' ∘ x) (e ∘ x)) = Δ x by rw [k, ← this .univ, Finset.piecewise_univ]; exact dvd_mul_left _ _
  intro s
  induction s using Finset.induction with
  | empty => rw [Finset.piecewise_empty, h]; rfl
  | insert i s m ih =>
    obtain ⟨b, hb, k⟩ := GaloisFormGerms.slot (e := id) (Δ := Θ) ⟨n, _, _, D, u, P, fun _ => rfl⟩ (s.piecewise (e' ∘ x) (e ∘ x)) i
    rw [Finset.piecewise_insert, k, ← ih]
    exact (eq i b hb).trans ((k _).symm.trans (congrArg Θ (by simp [m])))

theorem up (hK : Ground B K) (c : Chain K.toSubgroup S T) (et : (S \ pPlaces p).Nonempty) (h : P.Prim S W) : P.Prim T W := by
  induction c with
  | refl => exact h
  | @step S T hS w hw φ hφ l hl _ ih =>
    refine ih (et.mono (Set.diff_subset_diff_left Set.subset_union_left)) fun Δ' ⟨z', hz', h'⟩ => ?_
    have hT := hS.union (w.isPrimeSet_prime K)
    have := zpFinite hS
    have := zpFinite hT
    obtain ⟨Δ, hΔ⟩ := P.exists_isXi W hK hS et isBranch_one fun _ _ _ _ => rfl
    obtain ⟨x, hx, pr⟩ := h Δ hΔ
    obtain ⟨z, hz, h⟩ := hΔ
    have un (T) : CharacterCase.univ W T (K := K) 1 = .ofChar (universalChar W K.toSubgroup T) := MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [CharacterCase.univ]
    rw [un] at h h'
    have st := (hT.1.diff (isLevel_pPlaces _).stable).stable
    let j := (lower K.toSubgroup W (Set.subset_union_left (s := S) (t := w.prime K))).toRingHom
    have : IsLocalHom j := local_push _
    have a := h.level hS.stable hT.stable (hS.1.diff (isLevel_pPlaces _).stable).stable (fun _ h => h.1) Set.subset_union_left hz (isRep_universalChar W hS)
      (v := fun _ : Unit => w) ⟨fun _ => ⟨.inr ⟨1, one_mem _, one_smul _ _⟩, hw⟩, fun v k => ⟨(), k.1.resolve_left k.2⟩, by simp⟩ fun _ => hφ
    have b := h'.map hT.1 st (isRep_universalChar W hT) j j fun _ => rfl
    rw [show (MatRep.ofChar (universalChar W K.toSubgroup _)).map j = .ofChar (universalChar W K.toSubgroup S) from MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [j]] at b
    rw [Set.union_comm (S \ _), Set.diff_union_diff_cancel Set.subset_union_left hS.2] at a
    obtain ⟨r, e⟩ := rebase b a (x := P.tup x) fun i b hb => GaloisFormGerms.sym_base hb st ⟨.inl hz.1, hz.2⟩ hz' fun r => by
      rw [show Lines.inK _ (P.tup x i) = P.loc _ (x i) from dif_pos _]
      simp [show toCl _ S (P.loc _ (x i)) = 1 from Abelianization.commutator_subset_ker ((toCl _ S).comp (P.loc _)).toMonoidHom (hx i)]
    have := isPrimitive_mul.mpr ⟨isPrimitive_euler W hl, pr⟩
    rw [show (1 - of W (toCl _ S φ)) * Δ (P.tup x) = j (Δ' (P.tup x)) * r by simpa using e] at this
    exact ⟨x, hx, .of_push _ (isPrimitive_mul.mp this).1⟩

end GaloisFormPrimitivity

variable (P W) in
theorem Places.exists_prim (hK : Ground B K) (hS : IsLevel K S) : ∃ T, S ⊆ T ∧ Ample K.toSubgroup T ∧ P.Prim T W := by
  have hp : p ≠ 2 := by have := B.seven_le; omega
  obtain ⟨E, hE⟩ := exists_imagQuad (good B true) (hK.isOver _)
  obtain ⟨z, -⟩ := exists_isStd B
  obtain ⟨S₁, k₁, wide, -⟩ := P.exists_wide z true W ⟨1, fun _ => rfl⟩ hK isBranch_one (fun _ _ _ _ => rfl) hS
  obtain ⟨S₂, k₂, am, -⟩ := C.exists_ample hp hE wide.level
  obtain ⟨S₃, k₃, lv, pr⟩ := GaloisFormPrimitivity.start (P := P) (W := W) hp hK am (wide_mono wide am.level k₂)
  obtain ⟨T, k, am, -⟩ := C.exists_ample hp hE lv
  exact ⟨T, k₁.trans (k₂.trans (k₃.trans k)), am, GaloisFormPrimitivity.up hK (am.chain lv k) (etale_eq (B := B) ▸ (wide_mono wide lv (k₂.trans k₃)).et) pr⟩

end ArtinSoluble.L.CharacterCase
