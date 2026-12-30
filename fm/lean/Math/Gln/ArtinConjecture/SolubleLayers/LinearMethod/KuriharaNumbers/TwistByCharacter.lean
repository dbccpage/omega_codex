import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Comultiplication
noncomputable section
namespace ArtinSoluble.L.KuriharaNumbers
open Function
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L' : LimitField p} [B.Over L.toSubgroup] [B.Over L'.toSubgroup]
  {Λ R R' ι κ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [CommRing R] [CommRing R']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
  {T : KuriharaLevel L} {x : BoundaryTwist B L Λ R} {η η' : 𝔾 p → R}

theorem KuriharaLevel.isFin_of (mul : ∀ g ∈ L, ∀ h ∈ L, η (g * h) = η g * η h) {k : ℕ} (pow : ∀ g ∈ L, η g ^ p ^ k = 1) (U : LimitField p)
    (triv : ∀ g ∈ L, g ∈ U → η g = 1) (unr : ∀ w ∉ T.S, ∀ g ∈ w.I, g ∈ L → η g = 1) : T.IsFin η := by
  have u g (h : g ∈ L) : IsUnit (η g) := .of_pow_eq_one (pow g h) (NeZero.ne _)
  obtain ⟨A, _, f, j, hA, e, i⟩ : ∃ (A : Type) (_ : CommGroup A) (f : L.toSubgroup →* A) (j : A →* R), (∀ a : A, a ^ p ^ k = 1) ∧
      (∀ g, j (f g) = η g) ∧ Injective j :=
    ⟨rootsOfUnity (p ^ k) R, inferInstance, .mk' (fun g => ⟨(u g g.2).unit, Units.ext (pow g g.2)⟩) fun g h => Subtype.ext (Units.ext (mul g g.2 h h.2)),
      (Units.coeHom R).comp (Subgroup.subtype _), fun a => Subtype.ext a.2, fun _ => rfl, Units.val_injective.comp Subtype.val_injective⟩
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have one (g : L.toSubgroup) (h : η g = 1) : f g = 1 := i (by rw [e, h, map_one])
  have c : Continuous f := continuous_of_continuousAt_one f <| (continuousAt_const (y := 1)).congr <|
    Filter.mem_of_superset ((U.isOpen.preimage continuous_subtype_val).mem_nhds (one_mem U)) fun g h => (one g (triv g g.2 h)).symm
  obtain ⟨F, hF⟩ := Cl.exists_lift (S := T.S) (fun (a : A) h => ⟨⟨⊥, isOpen_discrete _⟩, h, k, hA⟩) ⟨f, c⟩ fun w hw g h => one g (unr w hw g h g.2)
  exact ⟨j.comp F.toMonoidHom, k, MonoidHom.ext fun g => (map_pow j _ _).symm.trans (by rw [hA, map_one]; rfl),
    fun g h => by rw [cl_of_mem h]; exact (congrArg j (hF _)).trans (e _)⟩

theorem KuriharaLevel.isFin_one : T.IsFin (1 : 𝔾 p → R) := ⟨1, 0, one_pow _, fun _ _ => rfl⟩
theorem KuriharaLevel.IsFin.mul (h : T.IsFin η) (h' : T.IsFin η') : T.IsFin (η * η') := by
  obtain ⟨ν, k, a, b⟩ := h; obtain ⟨ν', l, a', b'⟩ := h'
  exact ⟨ν * ν', k + l, by rw [mul_pow, pow_add, pow_mul, pow_mul' ν', a, a']; simp, fun g h => congrArg₂ (· * ·) (b g h) (b' g h)⟩
theorem KuriharaLevel.IsFin.map (h : T.IsFin η) (j : R →+* R') : T.IsFin (j ∘ η) := by
  obtain ⟨ν, k, a, b⟩ := h
  exact ⟨j.toMonoidHom.comp ν, k, MonoidHom.ext fun g => by simpa using congrArg j (DFunLike.congr_fun a g), fun g h => congrArg j (b g h)⟩
theorem KuriharaLevel.IsFin.mono (h : T.IsFin η) {T'} (le : T ≤ T') : T'.IsFin η := by
  obtain ⟨ν, k, a, b⟩ := h
  exact ⟨ν.comp (Cl.map le_rfl (show T.S ⊆ T'.S from le)).toMonoidHom, k, MonoidHom.ext fun _ => DFunLike.congr_fun a _,
    fun g h => (congrArg ν (Cl.map_cl _ _ h)).trans (b g h)⟩
theorem KuriharaLevel.IsFin.res (h : T.IsFin η) (le : L' ≤ L) : (T.res le).IsFin η := by
  obtain ⟨ν, k, a, b⟩ := h
  exact ⟨ν.comp (Cl.map (L := L'.toSubgroup) le subset_rfl).toMonoidHom, k, MonoidHom.ext fun _ => DFunLike.congr_fun a _,
    fun g h => (congrArg ν (Cl.map_cl _ _ h)).trans (b g (le h))⟩

namespace BoundaryTwist

theorem isMul (h : x.T.IsFin η) : x.IsMul η (x.mul η).f := by
  obtain ⟨ν, k, a, b⟩ := h
  obtain ⟨f, h, e⟩ := Edge.exists_akin x.f ν a
  exact Classical.epsilon_spec (p := x.IsMul η) ⟨f, fun g h => b g h ▸ e _, h⟩
theorem IsMul.eq {f} (h : x.IsMul η f) : (x.mul η).f = f := by
  have k : x.IsMul η (x.mul η).f := Classical.epsilon_spec (p := x.IsMul η) ⟨f, h⟩
  refine Edge.Akin.eq k.pow h.pow ((toCl_surjective _ _).forall.2 fun g => ?_)
  rw [← cl_coe]; exact (k.ch g g.2).trans (h.ch g g.2).symm
theorem IsMul.eq_mk {f} (h : x.IsMul η f) : x.mul η = ⟨x.T, f⟩ := congrArg (BoundaryTwist.mk x.T) h.eq
theorem coef_mul (h : x.T.IsFin η) : (x.mul η).coef = x.coef := RingHom.ext fun a => by
  simpa only [coef, iwasawaTwist, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply] using Edge.Akin.coeff (isMul h).pow a
@[simp] theorem mul_one (x : BoundaryTwist B L Λ R) : x.mul 1 = x := 
  IsMul.eq_mk (f := x.f) ⟨fun _ _ => (_root_.mul_one _).symm, 0, Edge.isHom_ppow _ 0, fun _ => rfl⟩
theorem mul_congr (x : BoundaryTwist B L Λ R) (e : ∀ g ∈ L, η g = η' g) : x.mul η = x.mul η' := by
  have : x.IsMul η = x.IsMul η' := funext fun f => propext ⟨fun h => ⟨fun g k => e g k ▸ h.ch g k, h.pow⟩, fun h => ⟨fun g k => (e g k).symm ▸ h.ch g k, h.pow⟩⟩
  rw [mul, this]
theorem mul_mul (h : x.T.IsFin η) (h' : x.T.IsFin η') : (x.mul η).mul η' = x.mul (η * η') := 
  have k := isMul (x := x.mul η) h'
  .symm <| IsMul.eq_mk ⟨fun g m => (k.ch g m).trans ((congrArg (· * η' g) ((isMul h).ch g m)).trans (mul_assoc ..)), Edge.Akin.trans k.pow (isMul h).pow⟩
theorem mul_map (h : x.T.IsFin η) (j : R →+* R') : (x.mul η).map j = (x.map j).mul (j ∘ η) := 
  .symm <| IsMul.eq_mk ⟨fun g m => (congrArg j ((isMul h).ch g m)).trans (map_mul j _ _), (isMul h).pow.imp fun _ h => h.imp fun _ h a => congrArg j (h a)⟩
theorem mul_raise (h : x.T.IsFin η) (le : x.T ≤ T) : (x.mul η).raise le = (x.raise le).mul η := by
  refine .symm <| IsMul.eq_mk ⟨fun g m => ?_, Edge.Akin.comp (isMul h).pow (Fam.isHom_map B le_rfl (show x.T.S ⊆ T.S from le))⟩
  simpa [ch, iwasawaTwist, Cl.map_cl (L := L.toSubgroup) le_rfl (show x.T.S ⊆ T.S from le) m] using (isMul h).ch g m
theorem mul_res (h : x.T.IsFin η) (le : L' ≤ L) : (x.mul η).res le = (x.res le).mul η := by
  have s : x.T.S ⊆ (x.T.res le).S := subset_rfl
  refine .symm <| IsMul.eq_mk ⟨fun g m => ?_, Edge.Akin.comp (isMul h).pow (Fam.isHom_map B le s)⟩
  simpa [ch, iwasawaTwist, -KuriharaLevel.res_S, Cl.map_cl (L := L'.toSubgroup) (K := L.toSubgroup) le s m] using (isMul h).ch g (le m)

theorem twist_ppow {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E : Edge p G) (ν : G →* Λˣ) (hν) {k : ℕ} (pow : ν ^ p ^ k = 1) (a) :
    E.twist ν hν (Edge.map (E.isHom_ppow k) (.id Λ) a) = Edge.map (E.isHom_ppow k) (.id Λ) a := by
  have e g : (ν g : Λ) ^ p ^ k = 1 := congrArg Units.val (DFunLike.congr_fun pow g)
  have e' g : algebraMap Λ (Iwasawa Λ G) (ν g) ^ p ^ k = 1 := by rw [← map_pow, e, map_one]
  have := Edge.iwasawa_hom_ext _ (PComplete.mem_maximalIdeal p Λ) (F := (Edge.twist₀ ν hν).comp (Iwasawa.push Λ (.id G ^ p ^ k)).toRingHom)
    (F' := (Iwasawa.push Λ (.id G ^ p ^ k)).toRingHom) (by simp) (by simp) (by simp [mul_pow, e'])
  exact DFunLike.congr_fun (Bdry.hom_ext (E.𝕀 Λ) (F' := (E.twist ν hν).comp (Edge.map (E.isHom_ppow k) (.id Λ)))
    (fun _ m => (Edge.extends_map (.id Λ) (E.isHom_ppow k)).mem (Ideal.mem_map_of_mem _ m))
    fun a => by simpa [Edge.twist_algebraMap] using congrArg (algebraMap _ (E.𝔸 Λ)) (this a).symm).symm a

theorem mul_eq_twist {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (j : Λ →+* A) [IsLocalHom j] (y : BoundaryTwist B L A R) (ν : Cl L.toSubgroup y.T.S →* Aˣ) (hν)
    {k : ℕ} (pow : ν ^ p ^ k = 1) (e : ∀ g ∈ L, y.coef (ν (cl L y.T.S g)) = η g) (a) :
    ((⟨y.T, y.f.comp (Edge.spec _ j)⟩ : BoundaryTwist B L Λ R).mul η).f a = y.f (Edge.twist _ ν hν (Edge.spec _ j a)) := by
  refine DFunLike.congr_fun (IsMul.eq (x := ⟨y.T, y.f.comp (Edge.spec _ j)⟩) (f := y.f.comp ((Edge.twist _ ν hν).comp (Edge.spec _ j)))
    ⟨fun g m => ?_, k, Edge.isHom_ppow _ k, fun a => ?_⟩) a
  · simp [ch, iwasawaTwist, ← e g m, coef, Edge.twist_algebraMap, mul_comm]
  · simp only [RingHom.comp_apply]; rw [Edge.spec_map, twist_ppow _ ν hν pow]

end BoundaryTwist
end ArtinSoluble.L.KuriharaNumbers
