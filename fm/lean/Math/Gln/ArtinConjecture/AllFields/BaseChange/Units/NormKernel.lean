import Gln.ArtinConjecture.AllFields.BaseChange.Units.GlobalCocycles
noncomputable section
namespace ArtinAllFields.BaseChange₃.UnitsAndCharacters
open ArtinSoluble Function
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {n : ℕ} {ψ : F.G → ZMod (p ^ n)}

theorem exists_ker_norm (h : F' ≤ F) (hψ : ψ ∈ S.homs _) (hk : ∀ g : F.G, ↑g ∈ F'.G ↔ ψ g = 0) :
    ∃ (g : F.G) (hg : ∀ x ∈ F'.G, g.1 * x * g.1⁻¹ ∈ F'.G), ∀ c : Cl F'.G S.set, Cl.map (K := F.G) h le_rfl c = 1 →
      ∃ y : Cl F'.G S.set, Cl.conj (S := S.set) g.1 hg (fun _ => (S.smul_mem_iff g.2).1) y / y = c := by
  have cψ : ψ ∈ Ch F.G _ := hψ.1
  obtain ⟨g, gen⟩ : ∃ g : F.G, ∀ x, ∃ (k : ℤ) (y : F'.G), x = g ^ k * Fld.res h y := by
    obtain ⟨⟨_, g, rfl⟩, e⟩ := IsCyclic.exists_generator (α := (additiveCharacterHom cψ).range)
    refine ⟨g, fun x => ?_⟩
    obtain ⟨k, e⟩ := e ⟨_, x, rfl⟩
    have e : ψ (g ^ k) = ψ x := (map_zpow (additiveCharacterHom cψ) g k).trans (congrArg Subtype.val e)
    exact ⟨k, ⟨_, (hk ((g ^ k)⁻¹ * x)).2 (by rw [additiveCharacter_mul cψ, additiveCharacter_inv cψ, e, neg_add_cancel])⟩, (mul_inv_cancel_left (g ^ k) x).symm⟩
  have nm (a : F.G) (x) (hx : x ∈ F'.G) : a.1 * x * a.1⁻¹ ∈ F'.G := by
    lift x to F.G using h hx
    exact (hk (a * x * a⁻¹)).2 (by simp [additiveCharacter_mul cψ, additiveCharacter_inv cψ, (hk x).1 hx])
  refine ⟨g, nm g, fun c hc => ?_⟩
  have : IsFiniteZpModule p (Cl F'.G S.set) := inferInstanceAs (IsFiniteZpModule p (S.above h).LevelClassGroup)
  let γ : Cl F'.G S.set →ₜ* Cl F'.G S.set := Cl.conj g.1 (nm g) fun _ => (S.smul_mem_iff g.2).1
  let f : Cl F'.G S.set →* Cl F'.G S.set := γ.toMonoidHom / .id _
  refine mem_of_chars (x := c) f.range (isCompact_range (IsFiniteZpModule.continuous f)).isClosed fun m χ cχ z => ?_
  let θ (x : F'.G) := χ (toCl F'.G S.set x)
  have cθ : θ ∈ Ch _ _ := comp_mem_additiveCharacters cχ (toCl F'.G S.set)
  let cj (a : F.G) (x : F'.G) : F'.G := ⟨_, nm a x x.2⟩
  have cj1 (x) : cj 1 x = x := by simp [cj]
  have cjm (a b x) : cj (a * b) x = cj a (cj b x) := by simp [cj, mul_assoc]
  have inv (a x) : θ (cj a x) = θ x := by
    have ig (x) : θ (cj g x) = θ x := by
      have : χ (γ (cl _ _ x) / cl _ _ x) = 0 := z _ ⟨_, rfl⟩
      rwa [additiveCharacter_div cχ, sub_eq_zero, Cl.conj_cl _ _ x.2, cl_of_mem (nm g x x.2), cl_coe] at this
    obtain ⟨k, y, rfl⟩ := gen a
    rw [cjm, zpow_induction_left (g := g) (P := fun a => ∀ x, θ (cj a x) = θ x) (fun x => by rw [cj1])
      (fun a e x => by rw [cjm, ig, e]) (fun a e x => by rw [← ig, ← cjm, mul_inv_cancel_left, e]) k]
    change θ (y * x * y⁻¹) = _
    simp [additiveCharacter_mul cθ, additiveCharacter_inv cθ]
  let W : Subgroup F.G := (additiveCharacterHom cθ).ker.map (Fld.res h).toMonoidHom
  have : W.Normal := ⟨by rintro _ ⟨x, hx, rfl⟩ a; exact ⟨cj a x, (inv a x).trans hx, rfl⟩⟩
  have cen (a : F.G) (x : F'.G) : Commute (QuotientGroup.mk' W a) (QuotientGroup.mk' W (Fld.res h x)) :=
    commutatorElement_eq_one_iff_commute.1 ((QuotientGroup.eq_one_iff (a * Fld.res h x * a⁻¹ * (Fld.res h x)⁻¹)).2
      ⟨cj a x * x⁻¹, (by rw [additiveCharacter_mul cθ, additiveCharacter_inv cθ, inv, add_neg_cancel] : θ (cj a x * x⁻¹) = 0), rfl⟩)
  have le : clKer F.G S.set ≤ W := by
    refine sInf_le ⟨?_, Subgroup.commutator_le.2 fun a _ b _ => ?_, ⟨n + m, fun a => ?_⟩, fun w hw a ha => ?_⟩
    · exact F'.K.isOpen.isOpenMap_inclusion (t := F.G) h _
        ((isOpen_discrete {0}).preimage ((continuous_of_mem_Ch cχ).comp (toCl F'.G S.set).continuous))
    · obtain ⟨⟨i, x, rfl⟩, j, y, rfl⟩ := And.intro (gen a) (gen b)
      rw [← QuotientGroup.ker_mk' W, MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute, map_mul]
      refine .mul_left ?_ (cen _ x).symm
      rw [map_mul]
      exact ((Commute.zpow_zpow_self g i j).map _).mul_right (cen _ y)
    · let x : F'.G := ⟨_, (hk (a ^ p ^ n)).2 (by rw [additiveCharacter_pow cψ, ZMod.natCast_self, zero_mul])⟩
      exact ⟨x ^ p ^ m, (by rw [additiveCharacter_pow cθ, ZMod.natCast_self, zero_mul] : θ (x ^ p ^ m) = 0), by rw [pow_add, pow_mul]; rfl⟩
    · exact ⟨⟨a, (hk a).2 ((homs_iff.1 hψ).2 w hw a ha)⟩, (congrArg χ (toCl_inertia hw (by exact ha))).trans (additiveCharacter_one cχ), rfl⟩
  obtain ⟨x, rfl⟩ := toCl_surjective _ _ c
  rw [← cl_coe, Cl.map_cl _ _ x.2, cl_of_mem (K := F.G) (h x.2)] at hc
  obtain ⟨y, hy, e⟩ := le ((QuotientGroup.eq_one_iff _).1 hc)
  obtain rfl : y = x := Subtype.ext (congrArg Subtype.val e :)
  exact hy

theorem exists_unit_norm (h : F' ≤ F) (s : Surjective (S.above h).art) (hψ : ψ ∈ S.homs _) (hk : ∀ g : F.G, ↑g ∈ F'.G ↔ ψ g = 0)
    {x : (S.above h).H} (hx : (S.above h).mapH S h x ∈ S.U) : ∃ a ∈ (S.above h).U, (S.above h).mapH S h a = (S.above h).mapH S h x := by
  obtain ⟨g, hg, k⟩ := exists_ker_norm h hψ hk
  obtain ⟨y, e⟩ := k ((S.above h).art x) (((S.above h).art_mapH_eq_map_art S h rfl x).symm.trans hx)
  obtain ⟨y, rfl⟩ := s y
  refine ⟨x / ((S.above h).levelConjugationHom (S.above h) g hg y / y), (Fld.Lev.mem_U _).2 ?_, ?_⟩
  · rw [map_div, map_div, (S.above h).art_conjH_eq_conj_art (S.above h) hg fun _ => S.smul_mem_iff g.2, div_eq_one]
    exact e.symm
  · rw [map_div, map_div, div_eq_self, div_eq_one]
    refine (S.above h).eq_of_loc (((S.above h).mapH S h).comp ((S.above h).levelConjugationHom (S.above h) g hg)) _ (fun w hw a ha => ?_) y
    change (S.above h).mapH S h ((S.above h).levelConjugationHom (S.above h) g hg _) = _
    rw [Fld.Lev.levelConjugationHom_loc _ _ hg hw ha.2, Fld.Lev.levelNormHom_loc _ _ h hw ha.2,
      (S.above h).levelNormHom_loc _ h ((S.smul_mem_iff g.2).2 hw) (hg a ha.2), S.loc_smul g.2]

end ArtinAllFields.BaseChange₃.UnitsAndCharacters
