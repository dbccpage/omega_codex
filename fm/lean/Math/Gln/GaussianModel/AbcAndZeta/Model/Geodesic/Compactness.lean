import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Tensor.LogBounds

open Filter Topology

namespace Tensor.Functional

variable {K : Type} [CommRing K] [ValuedDomainWithHeight K] {P : Type} {ι : Type*} {l : Filter ι}
  {G : ι → Functional K P}

noncomputable instance instTopologicalSpace : TopologicalSpace (Functional K P) :=
  .induced (⇑) inferInstance

@[fun_prop] protected theorem continuous_apply (a : Classes K P) :
    Continuous fun F : Functional K P => F a :=
  (continuous_apply a).comp continuous_induced_dom

@[fun_prop] theorem continuous_dist (p q : P) : Continuous fun F : Functional K P => F.dist p q :=
  ((Functional.continuous_apply _).log fun F => by simp [comap_ghz]).div_const _

theorem exists_tendsto [l.NeBot] (h : ∀ a, ∃ x, Tendsto (fun i => G i a) l (𝓝 x)) :
    ∃ F, Tendsto G l (𝓝 F) := by
  choose f hf using h
  have one : f 0 = 1 := tendsto_nhds_unique (hf 0) (by simp)
  have mul (a b) : f (a + b) = f a * f b :=
    tendsto_nhds_unique (hf _) (by simpa using (hf a).mul (hf b))
  have limit : Tendsto (fun i => ⇑(G i)) l (𝓝 f) := tendsto_pi_nhds.2 hf
  have obeys : Obeys f := isClosed_setOf_obeys.mem_of_tendsto limit (.of_forall (G · |>.obeys))
  exact ⟨⟨⟨f, one, mul⟩, obeys⟩, (IsInducing.induced _).tendsto_nhds_iff.2 limit⟩

theorem exists_mapClusterPt_of_dist_le [l.NeBot] (z : P)
    (h : ∀ p, ∃ b, ∀ᶠ i in l, (G i).dist z p ≤ b) : ∃ F, MapClusterPt F l G := by
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le l
  refine (exists_tendsto (l := 𝒰) fun a => ?_).imp fun _ limit => limit.mapClusterPt.mono le
  choose b hb using h
  obtain ⟨x, const⟩ := exists_comap_const_le P a
  obtain ⟨Q, c, hc, moved⟩ := exists_le_mul_exp_sum_dist P a
  have bounded : ∀ᶠ i in l, G i a ∈ Set.Icc 0 (.exp x * .exp (∑ v : Q, c * b v)) := by
    filter_upwards [eventually_all.2 fun v : Q => hb v] with i hi
    have spread : G i a ≤ (G i).comap (fun _ => z) a * .exp (∑ v : Q, c * (G i).dist z v) := by
      simpa using moved (G i) (fun _ => z) id
    exact ⟨nonneg .., by grw [spread, const, hi]⟩
  exact (isCompact_Icc.ultrafilter_le_nhds' (𝒰.map (G · a)) (le bounded)).imp fun _ => And.right

theorem isCompact_of_dist_le {C : Set (Functional K P)} (hC : IsClosed C) (z : P)
    (h : ∀ p, ∃ b, ∀ F ∈ C, F.dist z p ≤ b) : IsCompact C := by
  intro l _ le
  have mem : C ∈ l := le_principal_iff.1 le
  obtain ⟨F, cluster⟩ :=
    exists_mapClusterPt_of_dist_le (G := id) z fun p => (h p).imp fun _ => mem_of_superset mem
  exact ⟨F, hC.mem_of_mapClusterPt cluster mem, cluster⟩

end Tensor.Functional
