import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.FunctorsWithLetters
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace PatchedFunctors
open CategoryTheory ArtinAllFields.CyclicPatchedModules Sh IsLocalRing
variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A] {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞] {Y : Pre ι A 𝒞} {𝔅 : Set 𝒞}
  {t : Table p ι₀ ι k O} {π : A →+* O} {ϖ : A} {u : Fin r → A} {a : Fin r}

theorem Pre.nil [Fact p.Prime] {T : CochainComplex 𝒞 ℤ} {b} (within : Within b T) (res : Y.Res p (IsSMulRegular · ϖ) 𝔅 T.X) (laws : Y.Laws 𝔅 t π ϖ u a) {f : k → A}
    (odd : 2 < p) (ch : (p : k) = 0) [IsLocalRing O] [IsDomain O] [IsLocalHom π] (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    {𝒮 σ τ} {s γ : A} (ne : π s ≠ 0) (mϖ : ϖ ∈ 𝒮) (mu : ∀ a, u a ∈ 𝒮 ∧ π (u a) = 0) (mσ : σ ∈ nats Y.E.Φ 𝒮) (mτ : τ ∈ nats Y.E.Φ 𝒮)
    (div : ∀ V, IsDiv s γ (σ V) (τ V) (Set.range (fun ν => (Y.op V (t.lift ν)).E) ∪ (· • 1) '' insert ϖ (Set.range f)))
    (cases : IsUnit (t.θ t.Z) ∨ t.Zero (π s) 1 ∨ t.Zero (π s) (π γ) ∧ u a = 0) :
    NilOn (.span {ϖ}) ((totMap Y.proj).app T) (t.z (𝔄 := End _) f fun ν => (totMap (Y.X.op ν)).app T) ∧
      (IsUnit (t.θ t.Z) → NilOn (.span {ϖ}) (𝟙 _) (t.z (𝔄 := End _) f fun ν => (totMap (Y.X.op ν)).app T)) := by
  obtain ⟨g, φ, kos, nat, laws⟩ := laws
  obtain ⟨c, hc⟩ := su.exists.1 (t.unit.pow (p - 1)).exists_left_inv
  have dvd {a} (h : π a = 0) : ϖ ∣ a := Ideal.mem_span_singleton.1 (ker.le h)
  obtain ⟨ε, mem, same, zero, cut⟩ : ∃ ε : ∀ V, Finset (Fin r) → DegreewiseAddEnd (Y.E.Φ.obj V), (∀ J, (ε · J) ∈ nats Y.E.Φ 𝒮) ∧ (∀ V J b, u b ≠ 0 → ε V (insert b J) = ε V J) ∧
      (IsUnit (t.θ t.Z) → ε = 0) ∧ ∀ V ∈ 𝔅, (Y.obj V).Cut (.span {ϖ}) g (c • t.z f fun ν => (Y.op V ν).B) (c • t.z f fun ν => (Y.op V ν).X) (φ V) (ε V) := by
    by_cases un : IsUnit (t.θ t.Z)
    · exact ⟨0, fun _ => zero_mem _, fun _ _ _ _ => rfl, fun _ => rfl, fun V m => let ⟨_, _, _, _, l, po, _, _, n⟩ := laws V m; t.cut_unit odd ch su ker sec l po hc n un⟩
    obtain ⟨γ, τ, mτ, z, alt, div⟩ : ∃ γ : A, ∃ τ ∈ nats Y.E.Φ 𝒮, t.Zero (π s) (π γ) ∧ (u a ≠ 0 → ∀ V, DegreewiseAddEnd.of (γ • 1 : End (Y.E.Φ.obj V)) * τ V = 1) ∧
        ∀ V, IsDiv s γ (σ V) (τ V) (Set.range (fun ν => (Y.op V (t.lift ν)).E) ∪ (· • 1) '' insert ϖ (Set.range f)) := by
      rcases cases.resolve_left un with h | h
      · exact ⟨1, 1, one_mem _, by rwa [map_one], fun _ _ => by rw [one_smul]; rfl, fun V => ⟨⟨(div V).ch.1, fun _ _ _ => rfl⟩, (div V).right, fun _ => one_smul _, .one_right _,
          ⟨by simp [DegreewiseAddEnd.Lin], fun _ _ => rfl⟩, fun f m => ⟨((div V).const f m).1, .one_left _⟩⟩⟩
      · exact ⟨γ, τ, mτ, h.1, (absurd h.2 ·), div⟩
    refine ⟨fun V J => DegreewiseAddEnd.of (E := Y.E.Φ.obj V) (evalWords f (fun ν => (Y.op V (t.lift ν)).E) t.e) * (if a ∈ J then DegreewiseAddEnd.of (E := Y.E.Φ.obj V) (γ • 1) * τ V else 1) * (1 - σ V * DegreewiseAddEnd.of (E := Y.E.Φ.obj V) (s • 1)), fun J => ?_, fun V J b ne => ?_, (absurd · un),
      fun V m => ?_⟩
    rotate_right
    · obtain ⟨Φ, dZ, _, _, l, po, e, e', n⟩ := laws V m
      have := t.cut (Y := Y.obj V) (a := a) odd ch su ker sec l po hc n z ne e e' (div V)
      exact this
    · have e := Set.mem_of_eq_of_mem (s := SetLike.coe (nats Y.E.Φ 𝒮)) (funext fun V => congrArg DegreewiseAddEnd.of ((cl_app A Y.E.Φ V).rel_evalWords (a := Y.E.op ∘ t.lift) (fun _ => rfl) f t.e).symm) (of_mem 𝒮 _)
      rw [SetLike.mem_coe] at e
      have r := sub_mem (one_mem _) (mul_mem mσ (of_mem 𝒮 (s • 1)))
      by_cases h : a ∈ J <;> simp only [h, if_true, if_false]
      exacts [mul_mem (mul_mem e (mul_mem (of_mem 𝒮 (γ • 1)) mτ)) r, mul_mem (mul_mem e (one_mem _)) r]
    · by_cases h : a = b
      · simp only [alt (h ▸ ne), ite_self]
      · simp only [Finset.mem_insert, h, false_or]
  let Z : Fam A 𝒞 r := ⟨Y.E.Φ, _, _, _, Y.incl, Y.proj, _, _, _, (cl_sq A _).smul c ((cl_sq A _).z Y.op_incl f t), (cl_sq A _).smul c ((cl_sq A _).z Y.op_proj f t),
    All.list (P := fun _ => True) (by simp [All]) fun Z _ V i h => ModuleCat.subsingleton_of_isZero (Z.above V i h), ϖ, g, u, fun a => dvd (mu a).2, φ, kos, nat, ε,
    fun V V' f J => (mem J).1 V V' f, fun V J => ⟨(mem J).2.1 V, (mem J).2.2 V _ mϖ⟩, fun V J b i v => by
      by_cases h : u b = 0
      · simp [h]
      · rw [same V J b h]; exact (mem J).2.2 V _ (mu b).1 i v⟩
  obtain ⟨d, hd⟩ := dvd (a := p) (by simpa using congrArg (algebraMap k O) ch)
  have red {V V'} (h : Y.Red p (IsSMulRegular · ϖ) V V') : Z.Reduces V V' := ⟨h.1, h.2.imp fun f h => h.list fun _ h i => ⟨(h i).2.1, fun v z =>
    let ⟨w, e⟩ := ((h i).2.2 v).1 z; ⟨d • w, by rw [← e, smul_smul, ← hd, Nat.cast_smul_eq_nsmul]⟩⟩⟩
  obtain ⟨𝒬, top, res⟩ := res
  have app (X : Fn ι A 𝒞) (V) := (cl_app A X.Φ V).smul c ((cl_app A X.Φ V).z (a := X.op) (fun _ => rfl) f t)
  have key := Z.nilOn (𝒬 := 𝒬) (fun V m => (res V m).1) (fun V m => let ⟨_, _, m, _, m', a, b, e, V, m₀, r⟩ := res V m
    ⟨_, m, _, m', a, b, e.list fun _ => id, V, red r, congr((Y.obj V).Cut _ g $(app Y.B V) $(app Y.X V) (φ V) (ε V)).mpr (cut V m₀)⟩) within
    (fun k => (top k).imp fun _ h => ⟨h.1, red h.2⟩) fun Φ m k i => let ⟨_, _, _, _, h⟩ := top k
      h.list (Q := fun Φ => IsSMulRegular ((Φ.obj (T.X k)).X i) ϖ) (fun _ h => (h i).1) Φ m
  have e := ((Category.comp_id _).trans ((cl_tot A _ T).smul c ((cl_tot A _ T).z (a := Y.X.op) (fun _ => rfl) f t))).trans (Category.id_comp _).symm
  have un : IsUnit c := .of_map π _ (.of_mul_eq_one _ hc)
  exact ⟨nilOn_of key.1 (𝟙 _) (𝟙 _) rfl un e, fun h => nilOn_of (key.2 (zero h)) (𝟙 _) (𝟙 _) rfl un e⟩


end PatchedFunctors

end ArtinAllFields.EF.BlockStep₂
