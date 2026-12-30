import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.DecompositionGroup
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.TateEulerCharacteristic
namespace ArtinGaloisProofs.FiniteEulerCharacteristic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eventually_mul_eq_of_smoothCochain {X : Type} {H : Subgroup (Γ p)} {f : Γ p → X} (h : ArtinSoluble.PoitouTate₃.IsContinuousCochain1 f) :
    ∀ᶠ n in 𝓝 (1 : H), ∀ a : H, (fun k : H => f k) (a * n) = (fun k : H => f k) a := by
  obtain ⟨N, hN⟩ := h
  have h0 : (N : Set (Γ p)) ∈ 𝓝 ((1 : H) : Γ p) := N.isOpen'.mem_nhds (by simp)
  have h1 : Filter.Eventually (fun n : H => (n : Γ p) ∈ (N : Set (Γ p))) (𝓝 (1 : H)) :=
    (continuous_subtype_val.tendsto (1 : H)).eventually h0
  exact h1.mono fun n hn a => hN a n hn

variable {r : Γ p →* ArtinSoluble.GQ} {v : ArtinSoluble.QPlace} {H : Subgroup (Γ p)} {U : Subgroup ArtinSoluble.GQ}

theorem isMod_ext (o : ArtinSoluble.LocEuler.Onto (r.comp H.subtype) (v.D ⊓ U)) {N : Type} [AddCommGroup N]
    {σ : Γ p → N →+ N} {S : ArtinSoluble.GQ → N →+ N} (m : ArtinSoluble.PoitouTate₃.IsMod σ H p) (Ss : ArtinSoluble.PoitouTate₃.IsContinuousCochain1 S)
    (Se : ∀ k : H, S ((r.comp H.subtype) k) = σ k) : ArtinSoluble.PoitouTate₃.IsMod S (v.D ⊓ U) p := by
  refine ⟨m.finite, m.tors, Ss, ⟨fun x => ?_, o.all.2 fun a => o.all.2 fun b x => ?_⟩⟩
  · have := Se 1
    simp only [map_one, OneMemClass.coe_one] at this
    rw [this]
    exact m.act.one x
  · rw [← map_mul, Se, Se, Se]
    exact m.act.mul _ a.2 _ b.2 x

theorem H0_eq (o : ArtinSoluble.LocEuler.Onto (r.comp H.subtype) (v.D ⊓ U)) {N : Type} [AddCommGroup N]
    {σ : Γ p → N →+ N} {S : ArtinSoluble.GQ → N →+ N} (Se : ∀ k : H, S ((r.comp H.subtype) k) = σ k) :
    ArtinSoluble.PoitouTate₃.H0 S (v.D ⊓ U) = ArtinSoluble.PoitouTate₃.H0 σ H := by
  ext x
  constructor
  · intro h a ha
    have := h _ (o.mem ⟨a, ha⟩)
    rwa [Se] at this
  · intro h
    exact o.all.2 fun k => by rw [Se]; exact h k k.2

theorem numClasses_eq (o : ArtinSoluble.LocEuler.Onto (r.comp H.subtype) (v.D ⊓ U)) (hr : Continuous r)
    {N : Type} [AddCommGroup N] {σ : Γ p → N →+ N} {S : ArtinSoluble.GQ → N →+ N}
    (Se : ∀ k : H, S ((r.comp H.subtype) k) = σ k) :
    ArtinSoluble.PoitouTate₃.numClasses S (v.D ⊓ U) {h | ArtinSoluble.PoitouTate₃.Z1 S (v.D ⊓ U) h} =
      ArtinSoluble.PoitouTate₃.numClasses σ H {h | ArtinSoluble.PoitouTate₃.Z1 σ H h} := by
  let φ : {h | ArtinSoluble.PoitouTate₃.Z1 S (v.D ⊓ U) h} → {h | ArtinSoluble.PoitouTate₃.Z1 σ H h} := fun x =>
    ⟨fun s => x.1 (r s), by
      obtain ⟨⟨K, hK⟩, hcyc⟩ := x.2
      refine ⟨⟨⟨⟨K.toSubgroup.comap r, K.isOpen'.preimage hr⟩, ?_⟩, fun a n hn => ?_⟩, fun a ha b hb => ?_⟩
      · have := K.isNormal'
        exact Subgroup.Normal.comap inferInstance r
      · simp only [map_mul]
        exact hK (r a) (r n) hn
      · have := hcyc (r a) (o.mem ⟨a, ha⟩) (r b) (o.mem ⟨b, hb⟩)
        rw [map_mul, this]
        congr 1
        exact congrArg (fun F : N →+ N => F (x.1 (r b))) (Se ⟨a, ha⟩)⟩
  have rel : ∀ x y, ArtinSoluble.PoitouTate₃.OneCoboundary S (v.D ⊓ U) (x.1 - y.1) ↔ ArtinSoluble.PoitouTate₃.OneCoboundary σ H ((φ x).1 - (φ y).1) := by
    intro x y
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, fun a ha => ?_⟩
      have := hm _ (o.mem ⟨a, ha⟩)
      rw [Se] at this
      exact this
    · rintro ⟨m, hm⟩
      exact ⟨m, o.all.2 fun k => by rw [Se]; exact hm k k.2⟩
  have eq1 := oneCoboundary_sub_equivalence S (v.D ⊓ U) {h | ArtinSoluble.PoitouTate₃.Z1 S (v.D ⊓ U) h}
  let Φ : Quot (fun x y : {h | ArtinSoluble.PoitouTate₃.Z1 S (v.D ⊓ U) h} => ArtinSoluble.PoitouTate₃.OneCoboundary S (v.D ⊓ U) (x.1 - y.1)) →
      Quot (fun x y : {h | ArtinSoluble.PoitouTate₃.Z1 σ H h} => ArtinSoluble.PoitouTate₃.OneCoboundary σ H (x.1 - y.1)) :=
    Quot.map φ fun x y h => (rel x y).1 h
  have eq2 := oneCoboundary_sub_equivalence σ H {h | ArtinSoluble.PoitouTate₃.Z1 σ H h}
  have inj : Function.Injective Φ := by
    intro X Y hXY
    induction X using Quot.ind with
    | mk x =>
    induction Y using Quot.ind with
    | mk y =>
    have := Quot.eqvGen_exact hXY
    rw [Equivalence.eqvGen_iff eq2] at this
    exact Quot.sound ((rel x y).2 this)
  have surj : Function.Surjective Φ := by
    intro X
    induction X using Quot.ind with
    | mk c =>
    obtain ⟨F, Fs, Fe⟩ := o.extend (f := fun k : H => c.1 k) (eventually_mul_eq_of_smoothCochain c.2.sm)
    have hF : ArtinSoluble.PoitouTate₃.Z1 S (v.D ⊓ U) F := ⟨Fs, o.all.2 fun a => o.all.2 fun b => by
      rw [← map_mul, Fe, Fe, Fe, Se]
      exact c.2.cyc _ a.2 _ b.2⟩
    refine ⟨Quot.mk _ ⟨F, hF⟩, Quot.sound ⟨0, fun a ha => ?_⟩⟩
    have := Fe ⟨a, ha⟩
    simp only [map_zero, sub_zero, Pi.sub_apply]
    show F (r a) - c.1 a = 0
    rw [sub_eq_zero]
    exact this
  exact Nat.card_congr (Equiv.ofBijective Φ ⟨inj, surj⟩)

theorem finEuler : FinEuler p := by
  intro M M' A _ _ _ ρ ρ' B H hH d
  obtain ⟨r, v, e⟩ := exists_emb' (p := p)
  obtain ⟨U, hUo, hU⟩ := exists_U e hH
  have o := onto e hU
  obtain ⟨R, Rs, Re⟩ := o.extend (f := fun k : H => ρ k) (eventually_mul_eq_of_smoothCochain d.left.sm)
  obtain ⟨R', Rs', Re'⟩ := o.extend (f := fun k : H => ρ' k) (eventually_mul_eq_of_smoothCochain d.right.sm)
  have dual : ArtinSoluble.PoitouTate₃.IsDual (ArtinSoluble.PoitouTate₃.ratCyclotomicCharacter p) (v.D ⊓ U) R R' B := by
    refine ⟨isMod_ext o d.left Rs Re, isMod_ext o d.right Rs' Re', d.tors, d.cyclic,
      o.all.2 fun k x y => ?_, d.sepLeft, d.sepRight⟩
    rw [Re, Re', d.equiv _ k.2]
    simp only [ArtinSoluble.PoitouTate₃.tw, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, e.eps]
  have key := ArtinSoluble.ClassicalResults.localEuler hUo v dual
  rw [if_pos e.char, relIndex_eq e hU, H0_eq o Re, H0_eq o Re'] at key
  rw [← key]
  exact (numClasses_eq o e.cont Re).symm

theorem finEulerC : FinEulerC := fun _ _ => finEuler

end
end ArtinGaloisProofs.FiniteEulerCharacteristic
