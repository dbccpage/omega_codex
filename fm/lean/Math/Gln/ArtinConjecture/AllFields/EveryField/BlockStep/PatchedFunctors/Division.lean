import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.Nilpotence
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace PatchedFunctors
open CategoryTheory ArtinAllFields.CyclicPatchedModules Sh IsLocalRing
open ArtinAllFields.OperatorCalculus (tens)
variable {p r : ℕ} [Fact p.Prime] {ι₀ ι A 𝔒 : Type} [CommRing A] [CommRing 𝔒] {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞]

def Const (φ : 𝔒 →+* A) (G : ModuleCat.{0} A ⥤ ModuleCat.{0} A) (E : 𝒞 ⥤ CyclicPatchedModules.Cx A) (op : ι₀ → End E) : Prop :=
  ∃ (N : 𝒞 → ℤ → ModuleCat.{0} 𝔒) (η : ∀ V i, (tens φ).F.obj (N V i) ⟶ (E.obj V).X i), (∀ V i, IsIso (G.map (η V i))) ∧
    let C V i V' j f := ∃ g, (tens φ).F.map g ≫ η V' j = η V i ≫ f
    (∀ V V' f i, C V i V' i ((E.map f).f i)) ∧ (∀ V i j, C V i V j ((E.obj V).d i j)) ∧ ∀ ν V i, C V i V i (((op ν).app V).f i)

variable (𝕄 : Tail 𝔒)

theorem Const.exists_div {E : 𝒞 ⥤ CyclicPatchedModules.Cx (DiscRing₂ 𝔒)} {op : ι₀ → End E} (h : Const MvPowerSeries.C 𝕄.G E op) : ∃ σ : Fin 2 → _,
    (∀ a, σ a ∈ nats (E ⋙ 𝕄.cx) (Set.range MvPowerSeries.C)) ∧ ∀ V, IsDiv (DiscRing₂.s 𝔒) (DiscRing₂.γ 𝔒) (σ 0 V) (σ 1 V) (Set.range fun ν => 𝕄.cx.map ((op ν).app V)) := by
  obtain ⟨N, η, iso, h₁, h₂, h₃⟩ := h
  obtain ⟨e, he⟩ : ∃ e : ∀ V i, _ ≃ₗ[DiscRing₂ 𝔒] _, ∀ V i v, (𝕄.G.map (η V i)).hom v = e V i v := ⟨fun V i => (asIso (𝕄.G.map (η V i))).toLinearEquiv, fun _ _ _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin 2 → ∀ V i, AddMonoid.End (𝕄.G.obj ((E.obj V).X i)), ∀ a V i v, σ a V i v = e V i (𝕄.shift a _ ((e V i).symm v)) :=
    ⟨fun a V i => ((e V i).toAddMonoidHom.comp (𝕄.shift a _)).comp (e V i).symm.toAddMonoidHom, fun _ _ _ _ => rfl⟩
  have key (a) {V i V' j f} (h : ∃ g, (tens _).F.map g ≫ η V' j = η V i ≫ f) (v) : σ a V' j ((𝕄.G.map f).hom v) = (𝕄.G.map f).hom (σ a V i v) := by
    obtain ⟨g, h⟩ := h
    obtain ⟨v, rfl⟩ := (e V i).surjective v
    have h (v) := congr((𝕄.G.map $h).hom v)
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, he] at h
    simp only [hσ, ← h, LinearEquiv.symm_apply_apply, 𝕄.nat]
  have lin (a V c i v) : σ a V i ((.C c : DiscRing₂ 𝔒) • v) = (.C c : DiscRing₂ 𝔒) • σ a V i v := by
    have l (c : DiscRing₂ 𝔒) (N v) : (𝕄.G.map (c • 𝟙 N)).hom v = c • v := by rw [𝕄.G.map_smul, 𝕄.G.map_id]; rfl
    exact (congrArg (σ a V i) (l ..).symm).trans ((key a (f := (.C c : DiscRing₂ 𝔒) • 𝟙 ((E.obj V).X i)) ⟨c • 𝟙 _, by simp [(tens _).smul]⟩ v).trans (l ..))
  have k (V i v) : DiscRing₂.s 𝔒 • σ 0 V i v = v ∧ σ 1 V i (DiscRing₂.γ 𝔒 • v) = v ∧ σ 0 V i (σ 1 V i v) = σ 1 V i (σ 0 V i v) ∧
      σ 0 V i (DiscRing₂.γ 𝔒 • v) = DiscRing₂.γ 𝔒 • σ 0 V i v ∧ σ 1 V i (DiscRing₂.s 𝔒 • v) = DiscRing₂.s 𝔒 • σ 1 V i v := by
    obtain ⟨v, rfl⟩ := (e V i).surjective v
    simp only [hσ, ← (e V i).map_smul, LinearEquiv.symm_apply_apply, 𝕄.right, 𝕄.left, 𝕄.comm, and_self]
  exact ⟨σ, fun a => ⟨fun V V' f i => key a (h₁ V V' f i), fun V i j => key a (h₂ V i j), fun V => Set.forall_mem_range.2 (lin a V)⟩, fun V =>
    ⟨⟨fun i j => key 0 (h₂ V i j), fun i j => key 1 (h₂ V i j)⟩, fun i v => (k V i v).1, fun i v => (k V i v).2.1, funext fun i => AddMonoidHom.ext fun v => (k V i v).2.2.1,
      ⟨fun i v => (k V i v).2.2.2.1, fun i v => (k V i v).2.2.2.2⟩, Set.forall_mem_range.2 fun ν =>
      ⟨funext fun i => AddMonoidHom.ext (key 0 (h₃ ν V i)), funext fun i => AddMonoidHom.ext (key 1 (h₃ ν V i))⟩⟩⟩

section
variable {k O : Type} [Field k] [CommRing O] [Algebra k O] (t : Table p ι₀ ι k O) (ϖ : A) (f : k → A) {W X W' X' : CyclicPatchedModules.Cx A}

def Nil (q : W ⟶ X) (op : ι → End X) : Prop := NilOn (.span {ϖ}) q (t.z f op) ∧ (IsUnit (t.θ t.Z) → NilOn (.span {ϖ}) (𝟙 _) (t.z f op))

variable {t ϖ f} in
theorem Nil.iso {q : W ⟶ X} {op} (h : Nil t ϖ f q op) (a : W ⟶ W') (i : IsIso a) (b : X ⟶ X') (j : IsIso b) {q'} {op' : ι → End X'} (e : q ≫ b = a ≫ q') (c : ∀ ν, op ν ≫ b = b ≫ op' ν) :
    Nil t ϖ f q' op' :=
  have c : (t.z f op : End X) ≫ b = b ≫ ((1 : A) • t.z f op' : End _) := by rw [one_smul]; exact (cl_sq A b).z c f t
  ⟨nilOn_of h.1 (inv a) b (by simp [e]) isUnit_one c, fun u => nilOn_of (h.2 u) (inv b) b (by simp) isUnit_one c⟩
end

theorem ker_map [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] {ϖ : 𝔒} (irr : Irreducible ϖ) : RingHom.ker (MvPowerSeries.map (residue 𝔒)) = .span {(.C ϖ : DiscRing₂ 𝔒)} := by
  have dv (c) : residue 𝔒 c = 0 ↔ ϖ ∣ c := by rw [residue_eq_zero_iff, irr.maximalIdeal_eq, Ideal.mem_span_singleton]
  refine le_antisymm (fun f h => ?_) (by simp [(dv ϖ).2])
  choose g e using fun i => (dv _).1 (congrFun h i)
  exact Ideal.mem_span_singleton.2 ⟨g, MvPowerSeries.ext fun i => (e i).trans (MvPowerSeries.coeff_C_mul i g ϖ).symm⟩

theorem Pre.nil_tail [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] [CharZero 𝔒] {Y : Pre ι (DiscRing₂ 𝔒) 𝒞} {t : Table p ι₀ ι (ResidueField 𝔒) (DiscRing₂ (ResidueField 𝔒))} {ϖ : 𝔒} (irr : Irreducible ϖ)
    {T : CochainComplex 𝒞 ℤ} {b 𝔅} {u : Fin r → 𝔒} {a} (within : Within b T) (res : Y.Res p (Module.Flat (DiscRing₂ 𝔒) ·) 𝔅 T.X)
    (laws : Y.Laws 𝔅 t (MvPowerSeries.map (residue 𝔒)) (.C ϖ) (fun a => .C (u a)) a) (odd : 2 < p) (ch : (p : ResidueField 𝔒) = 0) {s : _ → 𝔒} (sec : ∀ c, residue 𝔒 (s c) = c)
    (mu : ∀ a, residue 𝔒 (u a) = 0) (const : Const MvPowerSeries.C 𝕄.G Y.E.Φ fun ν => Y.E.op (t.lift ν))
    (cases : IsUnit (t.θ t.Z) ∨ t.Zero (DiscRing₂.s _) 1 ∨ t.Zero (DiscRing₂.s _) (DiscRing₂.γ _) ∧ u a = 0) :
    Nil t (.C ϖ : DiscRing₂ 𝔒) (fun c => .C (s c)) ((totMap (Y.map 𝕄.G).proj).app T) fun ν => (totMap ((Y.map 𝕄.G).X.op ν)).app T := by
  obtain ⟨σ, m, div⟩ := const.exists_div
  have : IsDomain (DiscRing₂ (ResidueField 𝔒)) := NoZeroDivisors.to_isDomain _
  refine Pre.nil (s := DiscRing₂.s 𝔒) (γ := DiscRing₂.γ 𝔒) within (res.map 𝕄.G _ fun M N f ⟨_, q⟩ => ⟨(𝕄.reg M).2 ϖ irr.ne_zero, ?_⟩) (laws.map 𝕄.G) odd ch
    (fun f => ⟨fun i => s (f i), funext fun _ => sec _⟩) (ker_map irr) (fun c => by rw [MvPowerSeries.map_C, sec]; rfl)
    (by simpa [DiscRing₂.s] using nonZeroDivisors.ne_zero MvPowerSeries.X_mem_nonzeroDivisors) (Set.mem_range_self ϖ) (by simp [mu]) (m 0) (m 1) (fun V => { div V with const := ?_ })
    (by simpa [DiscRing₂.s, DiscRing₂.γ, map_eq_zero_iff _ MvPowerSeries.C_injective] using cases)
  · have := 𝕄.quot M N f p (Nat.cast_ne_zero.2 (by omega)) q.1
    simp only [map_natCast, Nat.cast_smul_eq_nsmul] at this
    exact this q.2
  · rintro f (h | ⟨c, h, rfl⟩)
    · exact (div V).const f h
    have l (a) := (m a).2.2 V c (by obtain rfl | ⟨_, rfl⟩ := h <;> exact ⟨_, rfl⟩)
    exact ⟨funext fun i => AddMonoidHom.ext (l 0 i), funext fun i => AddMonoidHom.ext (l 1 i)⟩

end PatchedFunctors

end ArtinAllFields.EF.BlockStep₂
