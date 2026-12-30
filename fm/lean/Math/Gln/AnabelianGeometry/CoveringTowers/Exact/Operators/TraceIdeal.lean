import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Model
import Gln.AnabelianGeometry.CoveringTowers.Exact.Operators.Transpose

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Operators

open Filter Iwasawa IsLocalRing Topology

variable {p : ℕ} [Fact p.Prime]

theorem exists_apply_pow_add (n : ℕ) :
    ∃ d : LocallyConstant ℤ_[p] (ZMod p), ∀ a, d (p ^ n + a) = d a + 1 := by
  have hp := (Fact.out : p.Prime).pos
  have h : IsLocallyConstant (PadicInt.toZModPow (p := p) (n + 1)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    filter_upwards [Metric.closedBall_mem_nhds a (zpow_pos (Nat.cast_pos.2 hp) (-(n + 1 : ℕ)))] with b hb
    rwa [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow,
      ← dist_eq_norm]
  refine ⟨⟨_, h.comp fun a => ((a.val / p ^ n : ℕ) : ZMod p)⟩, fun a => ?_⟩
  have e : (p ^ n + a : ℤ_[p]).toZModPow (n + 1) = (p ^ n + (a.toZModPow (n + 1)).val : ℕ) := by simp
  simp only [LocallyConstant.coe_mk, Function.comp_apply, e, ZMod.val_natCast]
  generalize (a.toZModPow (n + 1)).val = m
  rw [pow_succ, Nat.mod_mul_right_div_self, ZMod.natCast_mod, Nat.add_div_left _ (pow_pos hp n),
    Nat.cast_succ]

section Free

variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  (K : Crowell p T)

include K in
theorem frequently_exists_regular_sub (f : LocallyConstant T (ZMod p)) :
    ∃ᶠ x in 𝓝 1, ∃ f', regular (ZMod p) x f' - f' = f := by
  have := K.isFree
  have hf : ∀ᶠ x in 𝓝 (1 : T), ∀ y ∈ Set.univ, f (x⁻¹ * y) - f y = 0 :=
    isCompact_univ.eventually_forall_of_forall_eventually fun y _ => by
      simpa using ((f.isLocallyConstant.comp_continuous (continuous_fst.inv.mul continuous_snd)).sub
        (f.isLocallyConstant.comp_continuous continuous_snd)).eventually_eq (1, y)
  refine frequently_iff.2 fun {U} hU => ?_
  obtain ⟨n, hn⟩ := (IsFree.eventually_pow_mem (p := p) (inter_mem hU hf)).exists
  obtain ⟨d, hd⟩ := exists_apply_pow_add (p := p) n
  let i : Fin K.rank := ⟨0, K.rank_pos⟩
  obtain ⟨h₁, h₂⟩ := hn (K.basis i)⁻¹
  refine ⟨_, h₁, f * d.comap ⟨_, continuous_toAdd.comp (map_continuous (K.isBasis.coord i))⟩, ?_⟩
  ext y
  rw [LocallyConstant.sub_apply, regular_apply, LocallyConstant.mul_apply, sub_eq_zero.1 (h₂ y trivial)]
  simp [hd, mul_add]

omit [CompactSpace T] in
theorem eventually_of_sub_one_mem {J : Ideal (Iwasawa p T)} (hp : (p : Iwasawa p T) ∈ J)
    (h : ∀ (l : Module.Dual (Iwasawa p T) K.module) v, l v ∈ J) : ∀ᶠ x in 𝓝 1, of p x⁻¹ - 1 ∈ J := by
  have := K.isFree
  have hJ : maximalIdeal _ ≤ J.radical := by
    rw [Ideal.radical_eq_sInf, maximalIdeal_eq_span_sup]
    refine le_sInf fun q ⟨hq, _⟩ => sup_le ((Ideal.span_singleton_le_iff_mem _).2 (hq hp)) ?_
    by_contra hne
    obtain ⟨s, hs, ⟨F⟩⟩ := K.exists_frame q hne
    have := h (LinearMap.proj ⟨0, by have := K.four_le; omega⟩ ∘ₗ F.toFree) (F.ofFree 1)
    exact hs (hq (by simpa [F.toFree_ofFree] using this))
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ (IsNoetherian.noetherian _)
  have hc : Continuous fun x : T => of p x⁻¹ - 1 := (continuous_of.comp continuous_inv).sub continuous_const
  exact mem_of_superset (((isOpen_maximalIdeal_pow p T n).preimage hc).mem_nhds (by simp)) fun _ hx => hn hx

end Free

variable {g : ℕ} {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

theorem exists_intertwines_transposeForm (M : Model Φ) (v : M.complex.module) :
    ∃ α, Intertwines (translation Φ) (regular (ZMod p)) α ∧
      ∀ l f y, α (transposeForm M l f) y = integralMod f (of p y * l v) := by
  obtain ⟨z, hz⟩ := M.surjective (.ofAdd v)
  refine ⟨⟨⟨fun t => ⟨fun y => translation Φ y⁻¹ t z,
    ((isLocallyConstant_translation Φ t).comp_continuous continuous_inv).comp (· z)⟩,
    fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩, fun x t => ?_, fun l f y => ?_⟩
  · ext
    simp [translation_translation]
  · simp [← intertwines_transposeForm M l _ _, integralMod_regular, hz]

theorem hasOpenTraceIdeal (h : Setting ρ Φ) : HasOpenTraceIdeal (translation Φ) := by
  obtain ⟨M⟩ := nonempty_model Φ h.two_le
  unfold HasOpenTraceIdeal
  generalize hV : Submodule.span (ZMod p)
    (_ : Set (Module.End (ZMod p) (LocallyConstant (Layer Φ.kernel) (ZMod p)))) = V
  let J : Ideal (Iwasawa p (Layer Φ.kernel)) :=
    { carrier := {a | ∀ c, ∃ X ∈ V, ∀ f y, X f y = integralMod f (of p y * (c * a))}
      zero_mem' := fun _ => ⟨0, V.zero_mem, by simp⟩
      add_mem' := fun ha hb c => by
        obtain ⟨X, hX, e⟩ := ha c
        obtain ⟨Y, hY, e'⟩ := hb c
        exact ⟨X + Y, V.add_mem hX hY, by simp [e, e', mul_add]⟩
      smul_mem' := fun b a ha c => by simpa only [smul_eq_mul, mul_assoc] using ha (c * b) }
  refine (eventually_of_sub_one_mem M.complex (J := J) (fun c => ?_) fun l v c => ?_).mono fun x hx => ?_
  · exact ⟨0, V.zero_mem, fun f y => by rw [← mul_assoc, mul_comm]; simp⟩
  · obtain ⟨α, hα, e⟩ := exists_intertwines_transposeForm M v
    exact ⟨_, hV.le (Submodule.subset_span ⟨α, _, hα, intertwines_transposeForm M (c • l), rfl⟩), e _⟩
  · obtain ⟨X, hX, e⟩ := hx 1
    convert hX
    ext f y
    rw [e, one_mul, mul_sub, ← map_mul, mul_one, map_sub, integralMod_of, integralMod_of, mul_comm]
    rfl

theorem hasEnoughCoefficients (h : Setting ρ Φ) : HasEnoughCoefficients (translation Φ) := by
  obtain ⟨M⟩ := nonempty_model Φ h.two_le
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨x, ⟨f', rfl⟩, hx⟩ :=
    ((frequently_exists_regular_sub M.complex f).and_eventually (hasOpenTraceIdeal h)).exists
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (LinearMap.applyₗ f') hx)
  rintro _ ⟨_, ⟨α, β, hα, -, rfl⟩, rfl⟩
  exact ⟨α, β f', hα, rfl⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Operators
