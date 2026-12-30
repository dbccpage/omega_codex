import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.UnitsStep
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {S' : F'.Lev} {ψ : F.G → ZMod p} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)}

theorem nonempty_stepUnits (h : S.HasStep S' ψ) (inert : ∀ w ∈ pPlaces p, ¬ BaseChange₃.Van ψ w) : Nonempty (StepUnits h) := by
  have s := SU.onto h.large.toFull; have s' := SU.onto h.large'.toFull
  obtain ⟨g, -, hg⟩ := SU.exists_D h (inert _ E.v_mem) 1
  obtain ⟨ι, hι⟩ := SU.exists_incl h hg
  obtain ⟨u, hu⟩ := SU.exists_norm_eq_of_local_hasse h BaseChange₃.UnitsAndCharacters.root_mem (SU.comp_root h)
  obtain ⟨β, hβ⟩ : ∃ β : S'.U, S.kummerClass (SU.nm h β) = ψ := by
    obtain ⟨a, m, k⟩ := BaseChange₃.UnitsAndCharacters.kummerClass_surjective s h.mem
    obtain ⟨β, rfl⟩ := SU.exists_norm_eq_of_local_hasse h m (k ▸ SU.comp_self s m)
    exact ⟨β, k⟩
  obtain ⟨α, mα, hα⟩ := (BaseChange₃.UnitsAndCharacters.kummerClass_eq_zero_iff s' (SU.nu_mem h (g := g) β.2)).1 <| by
    rw [SU.kummer_nu_eq_nm_comp_res h hg β.2, hβ]; exact funext fun x => (h.step.ker (Fld.res _ x)).1 x.2
  obtain ⟨m, hm⟩ : ∃ m, F.q = m * p := by obtain ⟨n, pos, e⟩ := F.q_spec; exact ⟨_, e.trans (pow_sub_one_mul pos.ne' p).symm⟩
  obtain ⟨G, hG⟩ : ∃ G : S'.U →* S'.U, ∀ a, (G a).1 = SU.act h g a := SU.exists_restrict (SU.act h g).toMonoidHom fun _ => SU.act_mem h
  obtain ⟨N, hN⟩ : ∃ N : S'.U →* S.U, ∀ a, (N a).1 = SU.nm h a := SU.exists_restrict (SU.nm h).toMonoidHom fun _ => SU.norm_mem_units₂ h
  obtain ⟨ν, hν⟩ := SU.exists_restrict (SU.nu h g) fun _ => SU.nu_mem h
  have it (i a) : (G^[i] a).1 = SU.act h (g ^ i) a := by rw [SU.act_pow]; exact Function.Semiconj.iterate_right (f := Subtype.val) hG i a
  have q : SU.nm h u ^ F.q = 1 := S.ext_proj fun v => by rw [hu, map_pow, map_one]; exact BaseChange₃.UnitsAndCharacters.rt_pow_q_eq_one _
  have q' : SU.nu h g u ^ F'.q = 1 := by rw [← hι, ← map_pow, h.step.q_eq, q, map_one]
  have k : S.kummerClass (SU.nm h u) = F.σ := by rw [hu, SU.kummerClass_root s]
  have k' : S'.kummerClass (SU.nu h g u) = F'.σ := by rw [SU.kummer_nu_eq_nm_comp_res h hg u.2, k]; exact funext (SU.σ_res h)
  have t := SU.mu_gen h.large.toFull hm (N u) (Subtype.ext (by rwa [Subgroup.coe_pow, hN])) (by rwa [hN])
  have t' := SU.mu_gen h.large'.toFull (h.step.q_eq.trans hm) (ν u) (Subtype.ext (by rwa [Subgroup.coe_pow, hν])) (by rwa [hν])
  rw [← map_pow] at t t'
  obtain ⟨j, e, c, e1, e2⟩ := SU.algebra' F.odd G ν N (fun y => Subtype.ext (by simp only [hν, SU.nu_apply, SubmonoidClass.coe_finset_prod, it]))
    (fun y => Subtype.ext (by rw [hN, hG, hN, SU.norm_act₂])) (fun y => Subtype.ext (by rw [it, SU.act_p]))
    (fun y => Subtype.ext (by rw [hG, hν, SU.act_nu h hg])) (fun y e => Subtype.ext (by rw [hν, ← hι, ← hN, e]; exact map_one ι))
    (u := u ^ m) (α := ⟨α, mα⟩) (β := β) (Subtype.ext (by rwa [map_pow, ← pow_mul, ← hm, Subgroup.coe_pow, hN])) t'.1 t'.2 t.2
    (Subtype.ext (hα.trans (hν β).symm))
    fun a b => SU.act_ne h inert hg mα (by rw [← hN ⟨α, mα⟩, a, hN, hβ]) (by rw [← hG ⟨α, mα⟩, b])
  have kp {a} (m : a ∈ S.U) : S.kummerClass (a ^ p) = 0 := (BaseChange₃.UnitsAndCharacters.kummerClass_eq_zero_iff s (pow_mem m p)).2 ⟨a, m, rfl⟩
  have ke : S.kummerClass (SU.nm h e) = ψ := by
    rw [← hN, e2, Subgroup.coe_mul, BaseChange₃.UnitsAndCharacters.kummerClass_mul s (N β).2 (c ^ p).2, hN, hβ, Subgroup.coe_pow, kp c.2, add_zero]
  have kσ : S.kummerClass (SU.nm h (SU.nu h g u)) = 0 := by
    simp only [SU.nu_apply, map_prod, SU.norm_act₂, Finset.prod_const, Finset.card_range, kp (SU.norm_mem_units₂ h u.2)]
  have mem (a : S'.U) (z : ∀ v, BaseChange₃.comp S (S.kummerClass (SU.nm h a)) v (BaseChange₃.UnitsAndCharacters.root S) = 0) : a.1 ∈ S'.U₀ :=
    (SU.nm_mem_U0_iff h inert a.2).1 <| (SU.mem_U₀ h.large.toFull h.deep h.step.f1.1 (SU.norm_mem_units₂ h a.2)).2 fun v => by
      rw [← SU.kummerClass_root s, SU.skew s (SU.norm_mem_units₂ h a.2) BaseChange₃.UnitsAndCharacters.root_mem, z, neg_zero]
  have maps : Set.MapsTo (SU.act h (g ^ j)) S'.U₀ S'.U₀ := fun a m => by
    rwa [← SU.nm_mem_U0_iff h inert (SU.act_mem h m.1), SU.norm_act₂, SU.nm_mem_U0_iff h inert m.1]
  exact ⟨{
    g := g ^ j, norm a := ⟨SU.nm h a, (SU.nm_mem_U0_iff h inert a.2.1).2 a.2⟩, act := maps.restrict
    σ := ⟨SU.nu h g u, (SU.nm_mem_U0_iff h inert (SU.nu_mem h u.2)).1 ⟨SU.norm_mem_units₂ h (SU.nu_mem h u.2), fun x _ => congrFun kσ x⟩⟩
    u := ⟨u, mem u (by rw [hu]; exact SU.comp_self s BaseChange₃.UnitsAndCharacters.root_mem)⟩, e := ⟨e, mem e (by rw [ke]; exact SU.comp_root h)⟩
    conj := SU.cj h _, norm_eq _ := rfl, act_eq _ := rfl, kummer_act a := congrFun (SU.kummer_onH_comp_onG s' (SU.cj h (g ^ j)) a.2.1)
    order a := Subtype.ext (by rw [maps.coe_iterate_restrict, ← SU.act_pow, SU.act_p])
    act_σ := Subtype.ext (SU.act_nu h hg _ _), pow_σ := q', kummer_sigma := k'
    act_e := (it j e).symm.trans (by rw [e1, ← pow_mul, ← hm, h.step.q_eq]; rfl)
    norm_σ := kσ, norm_u := k, norm_e := ke }⟩

end ArtinAllFields.EisensteinContinuation₃
