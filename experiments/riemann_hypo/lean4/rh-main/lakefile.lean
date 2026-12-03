import Lake
open Lake DSL

package «riemann_hypothesis_elementary» where

@[default_target]
lean_lib «ElementaryTier» where
  srcDir := "."
  roots := #[`ElementaryTier, `SobolevEmbeddingCutoff]
